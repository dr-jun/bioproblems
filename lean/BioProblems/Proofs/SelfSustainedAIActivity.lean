import BioProblems.Statements.SelfSustainedAIActivity

/-!
# Proofs for Dynamics of Self-Sustained Asynchronous-Irregular Activity in Random Networks of Spiking Neurons with Strong Synapses

Complete machine-checked Lean 4 proofs for Birgit Kriener, Håkon Enger, Tom Tetzlaff,
Hans E. Plesser, Marc-Oliver Gewaltig, and Gaute T. Einevoll (2014),
*Frontiers in Computational Neuroscience* 8:136
(DOI:10.3389/fncom.2014.00136, PMC4214205, PMID:25400575).
-/

namespace BioProblems.SelfSustainedAIActivity

/-! ## Elementary exponential, Taylor, and Gamma-moment integral helpers -/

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

private lemma exp_neg_ge_quintic {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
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
  have h3 : ∀ x : ℝ, 0 ≤ x → 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := fun x hx => by
    have h := nonneg_of_deriv_nonneg
      (f := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (f' := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by norm_num)
      (fun t => (((hasDerivAt_exp_neg t).fun_sub
        ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          (hd_pow 2 2 t)).fun_sub (hd_pow 3 6 t))).congr_deriv (by norm_num; ring)))
      (fun t ht => by linarith [h2 t ht]) hx
    linarith
  have h4 : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 :=
    fun x hx => by
      have h := nonneg_of_deriv_nonneg
        (f := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
        (f' := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (by norm_num)
        (fun t => ((((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          (hd_pow 2 2 t)).fun_sub (hd_pow 3 6 t)).fun_add (hd_pow 4 24 t)).fun_sub
          (hasDerivAt_exp_neg t)).congr_deriv (by norm_num; ring))
        (fun t ht => by linarith [h3 t ht]) hx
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

private lemma exp_nine_halves_gt : (897 / 10 : ℝ) < Real.exp (9 / 2) := by
  have h1 : (4477 / 1000 : ℝ) < Real.exp (3 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 7
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have h3 : (Real.exp (3 / 2)) ^ 3 = Real.exp (9 / 2) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow : (4477 / 1000 : ℝ) ^ 3 < (Real.exp (3 / 2)) ^ 3 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [h3] at hpow
  norm_num at hpow
  linarith

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id)

private lemma tendsto_pow_mul_exp_neg_mul_atTop (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => t ^ n * Real.exp (-a * t)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => (a * t) ^ n * Real.exp (-(a * t))) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (Filter.tendsto_id.const_mul_atTop ha)
  have h2 := h1.const_mul (a ^ n)⁻¹
  simp only [mul_zero] at h2
  refine h2.congr (fun t => ?_)
  have hane : a ^ n ≠ 0 := pow_ne_zero n (ne_of_gt ha)
  rw [mul_pow, show -(a * t) = -a * t by ring]
  field_simp [hane]

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ =>
      ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    (integrableOn_exp_mul_Ioi (show -(a / 2) < 0 by linarith) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow n).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ t ^ n * Real.exp (-a * t))]
    have hpow_le : ((a / 2) * t) ^ n / (n.factorial : ℝ) ≤ Real.exp ((a / 2) * t) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (a / 2) * t) (n + 1)
      have hle := Finset.single_le_sum (f := fun i => ((a / 2) * t) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      linarith
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have ha2 : 0 < (a / 2) ^ n := by positivity
    have htn : t ^ n ≤ ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * t) := by
      rw [mul_pow] at hpow_le
      have h1 : (a / 2) ^ n * t ^ n ≤ (n.factorial : ℝ) * Real.exp ((a / 2) * t) := by
        linarith [(div_le_iff₀ hfac).mp hpow_le]
      calc t ^ n = ((a / 2) ^ n * t ^ n) / (a / 2) ^ n := by field_simp [ne_of_gt ha2]
        _ ≤ ((n.factorial : ℝ) * Real.exp ((a / 2) * t)) / (a / 2) ^ n :=
          div_le_div_of_nonneg_right h1 (le_of_lt ha2)
        _ = ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * t) := by ring
    calc t ^ n * Real.exp (-a * t)
        ≤ ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * t) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right htn (le_of_lt (Real.exp_pos _))
      _ = ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  simpa only [pow_one] using integrableOn_pow_mul_exp_neg_mul_Ioi 1 ha

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t => -(1 / a) * Real.exp (-a * t))
    (g' := fun t => Real.exp (-a * t)) (a := 0) (l := 0)
    (fun t _ => ((hasDerivAt_exp_mul (-a) t).const_mul (-(1 / a))).congr_deriv
      (by field_simp [ne_of_gt ha]))
    (fun t _ => le_of_lt (Real.exp_pos _))
    (by simpa using (tendsto_exp_neg_mul_atTop ha).const_mul (-(1 / a)))
  rw [h]; simp

private lemma integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-a * t) = 1 / a ^ 2 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t => -((a * t + 1) / a ^ 2) * Real.exp (-a * t))
    (g' := fun t => t * Real.exp (-a * t)) (a := 0) (l := 0)
    (fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => -((a * x + 1) / a ^ 2)) (-(1 / a)) t :=
        (((((hasDerivAt_id' t).const_mul a).add_const (1 : ℝ)).div_const (a ^ 2)).neg).congr_deriv
          (by field_simp [ne_of_gt ha])
      exact (h1.fun_mul (hasDerivAt_exp_mul (-a) t)).congr_deriv
        (by field_simp [ne_of_gt ha]; ring))
    (fun t ht => mul_nonneg (le_of_lt ht) (le_of_lt (Real.exp_pos _)))
    (by
      have hadd := ((tendsto_pow_mul_exp_neg_mul_atTop 1 ha).const_mul (-(1 / a))).add
        ((tendsto_exp_neg_mul_atTop ha).const_mul (-(1 / a ^ 2)))
      simp only [mul_zero, add_zero] at hadd
      refine hadd.congr (fun t => ?_)
      simp only [pow_one]; field_simp [ne_of_gt ha]; ring)
  rw [h]; simp

private lemma integral_sq_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-a * t) = 2 / a ^ 3 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t => -((a ^ 2 * t ^ 2 + 2 * a * t + 2) / a ^ 3) * Real.exp (-a * t))
    (g' := fun t => t ^ 2 * Real.exp (-a * t)) (a := 0) (l := 0)
    (fun t _ => by
      have hp : HasDerivAt (fun x : ℝ => a ^ 2 * x ^ 2 + 2 * a * x + 2)
          (2 * a ^ 2 * t + 2 * a) t :=
        ((((hasDerivAt_pow 2 t).const_mul (a ^ 2)).fun_add
          ((hasDerivAt_id' t).const_mul (2 * a))).add_const (2 : ℝ)).congr_deriv
          (by norm_num; ring)
      have h1 := (hp.div_const (a ^ 3)).fun_neg
      exact (h1.fun_mul (hasDerivAt_exp_mul (-a) t)).congr_deriv
        (by field_simp [ne_of_gt ha]; ring))
    (fun t _ => mul_nonneg (sq_nonneg t) (le_of_lt (Real.exp_pos _)))
    (by
      have hadd := (((tendsto_pow_mul_exp_neg_mul_atTop 2 ha).const_mul (-(1 / a))).add
        ((tendsto_pow_mul_exp_neg_mul_atTop 1 ha).const_mul (-(2 / a ^ 2)))).add
        ((tendsto_exp_neg_mul_atTop ha).const_mul (-(2 / a ^ 3)))
      simp only [mul_zero, add_zero] at hadd
      refine hadd.congr (fun t => ?_)
      simp only [pow_one]; field_simp [ne_of_gt ha]; ring)
  rw [h]; simp

/-! ## Theorem 1: Alpha-synapse PSC/PSP ODE, moments, peak, and Table 2C audit -/

private lemma hasDerivAt_alphaPSP (Rm A tm ts t : ℝ)
    (htm : 0 < tm) (hts : 0 < ts) (hne : tm ≠ ts) :
    HasDerivAt (alphaPSP Rm A tm ts)
      ((Rm * alphaPSC A ts t - alphaPSP Rm A tm ts t) / tm) t := by
  unfold alphaPSP
  set d := 1 / ts - 1 / tm
  have htmne : tm ≠ 0 := ne_of_gt htm
  have htsne : ts ≠ 0 := ne_of_gt hts
  have hsubne : tm - ts ≠ 0 := sub_ne_zero.mpr hne
  have he1 : HasDerivAt (fun x : ℝ => Real.exp (-x / tm)) (-(1 / tm) * Real.exp (-t / tm)) t := by
    have h := hasDerivAt_exp_mul (-(1 / tm)) t
    have hfn : (fun x : ℝ => Real.exp (-(1 / tm) * x)) = (fun x : ℝ => Real.exp (-x / tm)) := by
      funext x; congr 1; ring
    rw [hfn] at h
    exact h.congr_deriv (by congr 2; ring)
  have he2 : HasDerivAt (fun x : ℝ => Real.exp (-x / ts)) (-(1 / ts) * Real.exp (-t / ts)) t := by
    have h := hasDerivAt_exp_mul (-(1 / ts)) t
    have hfn : (fun x : ℝ => Real.exp (-(1 / ts) * x)) = (fun x : ℝ => Real.exp (-x / ts)) := by
      funext x; congr 1; ring
    rw [hfn] at h
    exact h.congr_deriv (by congr 2; ring)
  have hterm1 := (he1.fun_sub he2).div_const (d ^ 2)
  have hterm2 := ((hasDerivAt_id' t).fun_mul he2).div_const d
  have hcomb := (hterm1.fun_sub hterm2).const_mul ((Rm * A * Real.exp 1) / (tm * ts))
  refine hcomb.congr_deriv ?_
  unfold alphaPSC
  have hexp : Real.exp (1 - t / ts) = Real.exp 1 * Real.exp (-t / ts) := by
    rw [← Real.exp_add]; congr 1; ring
  have hd_eq : d = (tm - ts) / (tm * ts) := by
    change 1 / ts - 1 / tm = (tm - ts) / (tm * ts)
    field_simp [htmne, htsne]
  rw [hexp, hd_eq]
  field_simp [htmne, htsne, hsubne]
  ring

private lemma hasDerivAt_alphaPSPKernel_factored (tm ts t : ℝ)
    (htm : 0 < tm) (hts : 0 < ts) (hne : tm ≠ ts) :
    HasDerivAt (alphaPSPKernel tm ts)
      ((Real.exp 1 / (tm ^ 2 * ts * (1 / ts - 1 / tm) ^ 2)) * Real.exp (-t / ts) *
        (1 + (tm / ts) * (1 / ts - 1 / tm) * t - Real.exp ((1 / ts - 1 / tm) * t))) t := by
  have hd : HasDerivAt (alphaPSPKernel tm ts)
      ((1 * alphaPSC 1 ts t - alphaPSPKernel tm ts t) / tm) t :=
    hasDerivAt_alphaPSP 1 1 tm ts t htm hts hne
  refine hd.congr_deriv ?_
  unfold alphaPSPKernel alphaPSP alphaPSC
  have htmne : tm ≠ 0 := ne_of_gt htm
  have htsne : ts ≠ 0 := ne_of_gt hts
  have hsubne : tm - ts ≠ 0 := sub_ne_zero.mpr hne
  have hd_eq : 1 / ts - 1 / tm = (tm - ts) / (tm * ts) := by field_simp [htmne, htsne]
  have hexp1 : Real.exp (1 - t / ts) = Real.exp 1 * Real.exp (-t / ts) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-t / ts) * Real.exp ((1 / ts - 1 / tm) * t) = Real.exp (-t / tm) := by
    rw [← Real.exp_add]; congr 1; field_simp [htmne, htsne]; ring
  rw [hexp1]
  have hrew :
      (Real.exp 1 / (tm ^ 2 * ts * (1 / ts - 1 / tm) ^ 2)) * Real.exp (-t / ts) *
        (1 + (tm / ts) * (1 / ts - 1 / tm) * t - Real.exp ((1 / ts - 1 / tm) * t)) =
      (Real.exp 1 / (tm ^ 2 * ts * (1 / ts - 1 / tm) ^ 2)) *
        (Real.exp (-t / ts) + (tm / ts) * (1 / ts - 1 / tm) * t * Real.exp (-t / ts) -
          Real.exp (-t / ts) * Real.exp ((1 / ts - 1 / tm) * t)) := by ring
  rw [hrew, hexp2, hd_eq]
  field_simp [htmne, htsne, hsubne]
  ring

private lemma alphaPSPKernel_peak_exists_full (tm ts : ℝ) (hts : 0 < ts) (hlt : ts < tm) :
    ∃ tStar : ℝ, 0 < tStar ∧
      Real.exp ((1 / ts - 1 / tm) * tStar) = 1 + (tm / ts) * (1 / ts - 1 / tm) * tStar ∧
      (∀ t : ℝ, tStar < t →
        1 + (tm / ts) * (1 / ts - 1 / tm) * t - Real.exp ((1 / ts - 1 / tm) * t) < 0) ∧
      HasDerivAt (alphaPSPKernel tm ts) 0 tStar ∧
      alphaPSPKernel tm ts tStar = (tStar / ts) * Real.exp (1 - tStar / ts) ∧
      (∀ t : ℝ, 0 ≤ t → alphaPSPKernel tm ts t ≤ alphaPSPKernel tm ts tStar) := by
  have htm : 0 < tm := lt_trans hts hlt
  have hne : tm ≠ ts := ne_of_gt hlt
  set w := 1 / ts - 1 / tm
  have hw : 0 < w := by
    change 0 < 1 / ts - 1 / tm
    rw [sub_pos, div_lt_div_iff₀ htm hts]; linarith
  set r := tm / ts
  have hr : 1 < r := (one_lt_div hts).mpr hlt
  let h : ℝ → ℝ := fun t => 1 + r * w * t - Real.exp (w * t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (w * (r - Real.exp (w * t))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + r * w * x) (r * w) t :=
      (((hasDerivAt_id' t).const_mul (r * w)).const_add (1 : ℝ)).congr_deriv (by ring)
    exact (h1.fun_sub (hasDerivAt_exp_mul w t)).congr_deriv (by ring)
  have hh_cont : Continuous h := by fun_prop
  set t0 := Real.log r / w
  have ht0_pos : 0 < t0 := div_pos (Real.log_pos hr) hw
  have hwt0 : w * t0 = Real.log r := mul_div_cancel₀ _ (ne_of_gt hw)
  have hh_t0_pos : 0 < h t0 := by
    dsimp only [h]
    rw [show r * w * t0 = r * (w * t0) by ring, hwt0, Real.exp_log (by linarith)]
    have hinv_ne : (1 / r : ℝ) ≠ 1 := by
      intro heq
      have : r = 1 := by field_simp [ne_of_gt (by linarith : 0 < r)] at heq; linarith
      linarith
    have hstrict : Real.log (1 / r) < 1 / r - 1 := by
      have hlog_ne : Real.log (1 / r) ≠ 0 := by
        rw [Real.log_ne_zero]
        refine ⟨ne_of_gt (by positivity), hinv_ne, by linarith [div_pos one_pos (by linarith : 0 < r)]⟩
      have h1 := Real.add_one_lt_exp hlog_ne
      rw [Real.exp_log (by positivity)] at h1
      linarith
    rw [one_div, Real.log_inv] at hstrict
    have hmul : r * (1 - r⁻¹) < r * Real.log r :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hr1 : r * (1 - r⁻¹) = r - 1 := by field_simp [ne_of_gt (by linarith : 0 < r)]
    linarith
  set tHi := max (t0 + 1) ((2 * r + 2) / w)
  have ht0_le_tHi : t0 ≤ tHi := le_trans (by linarith) (le_max_left _ _)
  have hh_tHi_neg : h tHi < 0 := by
    dsimp only [h]
    have hwtHi : 2 * r + 2 ≤ w * tHi := (div_le_iff₀' hw).mp (le_max_right _ _)
    have hexp_ge : 1 + w * tHi + (w * tHi) ^ 2 / 2 ≤ Real.exp (w * tHi) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ w * tHi) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hwt_pos : 0 < w * tHi := by linarith
    nlinarith
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc' ht0_le_tHi hh_cont.continuousOn
    ⟨le_of_lt hh_tHi_neg, le_of_lt hh_t0_pos⟩
  have ht0_lt_tStar : t0 < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1 with heq | hlt'
    · subst heq; linarith
    · exact hlt'
  have htStar_pos : 0 < tStar := lt_trans ht0_pos ht0_lt_tStar
  have hanti_t0 : StrictAntiOn h (Set.Ici t0) :=
    strictAntiOn_of_deriv_neg (convex_Ici t0) hh_cont.continuousOn
      (fun x hx => by
        rw [(hh_deriv x).deriv]
        have hgt_x : t0 < x := by simpa [interior_Ici] using hx
        have hwx : Real.log r < w * x := by
          calc Real.log r = w * t0 := hwt0.symm
            _ < w * x := mul_lt_mul_of_pos_left hgt_x hw
        have hexp_gt : r < Real.exp (w * x) := by
          calc r = Real.exp (Real.log r) := (Real.exp_log (by linarith)).symm
            _ < Real.exp (w * x) := Real.exp_lt_exp.mpr hwx
        exact mul_neg_of_pos_of_neg hw (by linarith))
  have h_pos_on_Ioo : ∀ t : ℝ, 0 < t → t < tStar → 0 < h t := by
    intro t ht_pos ht_lt
    by_cases hle : t ≤ t0
    · have hmono : StrictMonoOn h (Set.Icc 0 t0) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 t0) hh_cont.continuousOn
          (fun x hx => by
            rw [(hh_deriv x).deriv]
            have hx' : 0 < x ∧ x < t0 := by simpa [interior_Icc] using hx
            have hwx : w * x < Real.log r := by
              calc w * x < w * t0 := mul_lt_mul_of_pos_left hx'.2 hw
                _ = Real.log r := hwt0
            have hexp_lt : Real.exp (w * x) < r := by
              calc Real.exp (w * x) < Real.exp (Real.log r) := Real.exp_lt_exp.mpr hwx
                _ = r := Real.exp_log (by linarith)
            exact mul_pos hw (by linarith))
      have hh0 : h 0 = 0 := by simp [h]
      have := hmono (Set.left_mem_Icc.mpr (le_of_lt ht0_pos)) ⟨le_of_lt ht_pos, hle⟩ ht_pos
      linarith
    · push Not at hle
      have := hanti_t0 (le_of_lt hle) (le_of_lt ht0_lt_tStar) ht_lt
      linarith
  have h_neg_on_Ioi : ∀ t : ℝ, tStar < t → h t < 0 := fun t ht_gt => by
    have := hanti_t0 (le_of_lt ht0_lt_tStar) (le_of_lt (lt_trans ht0_lt_tStar ht_gt)) ht_gt
    linarith
  have hd_star : HasDerivAt (alphaPSPKernel tm ts) 0 tStar :=
    (hasDerivAt_alphaPSPKernel_factored tm ts tStar htm hts hne).congr_deriv
      (by have : 1 + r * w * tStar - Real.exp (w * tStar) = 0 := htStar_eq; rw [this, mul_zero])
  have hpeak_val : alphaPSPKernel tm ts tStar = (tStar / ts) * Real.exp (1 - tStar / ts) := by
    have hd_ode : HasDerivAt (alphaPSPKernel tm ts)
        ((1 * alphaPSC 1 ts tStar - alphaPSPKernel tm ts tStar) / tm) tStar :=
      hasDerivAt_alphaPSP 1 1 tm ts tStar htm hts hne
    have hnum : 1 * alphaPSC 1 ts tStar - alphaPSPKernel tm ts tStar = 0 :=
      (div_eq_zero_iff.mp (hd_ode.unique hd_star)).resolve_right (ne_of_gt htm)
    unfold alphaPSC at hnum
    linarith
  have hmax : ∀ t : ℝ, 0 ≤ t → alphaPSPKernel tm ts t ≤ alphaPSPKernel tm ts tStar := by
    intro t ht0
    have hcont : Continuous (alphaPSPKernel tm ts) := by unfold alphaPSPKernel alphaPSP; fun_prop
    by_cases hle : t ≤ tStar
    · have hmono : MonotoneOn (alphaPSPKernel tm ts) (Set.Icc 0 tStar) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar) hcont.continuousOn
          (fun x _ => (hasDerivAt_alphaPSPKernel_factored tm ts x htm hts hne).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hasDerivAt_alphaPSPKernel_factored tm ts x htm hts hne).deriv]
            have hx' : 0 < x ∧ x < tStar := by simpa [interior_Icc] using hx
            have hhx : 0 < h x := h_pos_on_Ioo x hx'.1 hx'.2
            have hfac : 0 < Real.exp 1 / (tm ^ 2 * ts * (1 / ts - 1 / tm) ^ 2) := by positivity
            exact le_of_lt (mul_pos (mul_pos hfac (Real.exp_pos _)) hhx))
      exact hmono ⟨ht0, hle⟩ (Set.right_mem_Icc.mpr (le_of_lt htStar_pos)) hle
    · push Not at hle
      have hanti : AntitoneOn (alphaPSPKernel tm ts) (Set.Ici tStar) :=
        antitoneOn_of_deriv_nonpos (convex_Ici tStar) hcont.continuousOn
          (fun x _ => (hasDerivAt_alphaPSPKernel_factored tm ts x htm hts hne).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hasDerivAt_alphaPSPKernel_factored tm ts x htm hts hne).deriv]
            have hx' : tStar < x := by simpa [interior_Ici] using hx
            have hhx : h x < 0 := h_neg_on_Ioi x hx'
            have hfac : 0 < Real.exp 1 / (tm ^ 2 * ts * (1 / ts - 1 / tm) ^ 2) := by positivity
            exact le_of_lt (mul_neg_of_pos_of_neg (mul_pos hfac (Real.exp_pos _)) hhx))
      exact hanti (Set.mem_Ici.mpr (le_refl tStar)) (le_of_lt hle) (le_of_lt hle)
  exact ⟨tStar, htStar_pos, by linarith [htStar_eq], h_neg_on_Ioi, hd_star, hpeak_val, hmax⟩

theorem solution_alpha_psp_kernel_ode_and_moments :
    StatementAlphaPSPKernelODEAndMoments := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Rm A tm ts htm hts hne
    have h0 : alphaPSP Rm A tm ts 0 = 0 := by unfold alphaPSP; simp
    refine ⟨h0, ?_, fun t => hasDerivAt_alphaPSP Rm A tm ts t htm hts hne⟩
    have hd0 := hasDerivAt_alphaPSP Rm A tm ts 0 htm hts hne
    rw [h0] at hd0
    exact hd0.congr_deriv (by unfold alphaPSC; simp)
  · intro A ts hA hts
    refine ⟨?_, ?_, ?_⟩
    · unfold alphaPSC
      rw [div_self (ne_of_gt hts), sub_self, Real.exp_zero]; ring
    · intro t _
      unfold alphaPSC
      have h1 : t / ts ≤ Real.exp (t / ts - 1) := by linarith [Real.add_one_le_exp (t / ts - 1)]
      have h2 : (t / ts) * Real.exp (1 - t / ts) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (1 - t / ts)))
        rw [← Real.exp_add, show t / ts - 1 + (1 - t / ts) = 0 by ring, Real.exp_zero] at hmul
        exact hmul
      nlinarith
    · have hrew : (fun t : ℝ => alphaPSC A ts t) =
          (fun t : ℝ => (A * Real.exp 1 / ts) * (t * Real.exp (-(1 / ts) * t))) := by
        funext t; unfold alphaPSC
        rw [show Real.exp (1 - t / ts) = Real.exp 1 * Real.exp (-(1 / ts) * t) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
      rw [hrew, MeasureTheory.integral_const_mul,
          integral_mul_exp_neg_mul_Ioi (one_div_pos.mpr hts)]
      field_simp [ne_of_gt hts]
  · intro Rm A tm ts hRm hA htm hts hne
    set a := 1 / tm
    set b := 1 / ts
    have ha : 0 < a := one_div_pos.mpr htm
    have hb : 0 < b := one_div_pos.mpr hts
    have htmne : tm ≠ 0 := ne_of_gt htm
    have htsne : ts ≠ 0 := ne_of_gt hts
    have hsubne : tm - ts ≠ 0 := sub_ne_zero.mpr hne
    set c0 := (Rm * A * Real.exp 1) / (tm * ts)
    set C1 := c0 / (b - a) ^ 2
    set C2 := -(c0 / (b - a) ^ 2)
    set C3 := -(c0 / (b - a))
    have hpsp_eq : ∀ t : ℝ, alphaPSP Rm A tm ts t =
        (C1 * Real.exp (-a * t) + C2 * Real.exp (-b * t)) + C3 * (t * Real.exp (-b * t)) := by
      intro t; unfold alphaPSP
      rw [show -t / tm = -a * t by simp only [a]; ring,
          show -t / ts = -b * t by simp only [b]; ring]
      change c0 * ((Real.exp (-a * t) - Real.exp (-b * t)) / (b - a) ^ 2 -
        t * Real.exp (-b * t) / (b - a)) = _
      ring
    have hint1 := (integrableOn_exp_neg_mul_Ioi ha).const_mul C1
    have hint2 := (integrableOn_exp_neg_mul_Ioi hb).const_mul C2
    have hint3 := (integrableOn_mul_exp_neg_mul_Ioi hb).const_mul C3
    have hint12 : MeasureTheory.IntegrableOn
        (fun t : ℝ => C1 * Real.exp (-a * t) + C2 * Real.exp (-b * t))
        (Set.Ioi 0) MeasureTheory.volume := hint1.add hint2
    have hM1 : ∫ t in Set.Ioi (0 : ℝ), alphaPSP Rm A tm ts t = alphaPSPMoment1 Rm A ts := by
      rw [funext hpsp_eq, MeasureTheory.integral_add hint12 hint3,
          MeasureTheory.integral_add hint1 hint2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul,
          integral_exp_neg_mul_Ioi ha, integral_exp_neg_mul_Ioi hb,
          integral_mul_exp_neg_mul_Ioi hb]
      unfold alphaPSPMoment1
      simp only [C1, C2, C3, c0, a, b]
      rw [show 1 / ts - 1 / tm = (tm - ts) / (tm * ts) by field_simp [htmne, htsne]]
      field_simp [htmne, htsne, hsubne]; ring
    have hM2 : ∫ t in Set.Ioi (0 : ℝ), (alphaPSP Rm A tm ts t) ^ 2 =
        alphaPSPMoment2 Rm A tm ts := by
      have hsq_eq : (fun t : ℝ => (alphaPSP Rm A tm ts t) ^ 2) =
          (fun t : ℝ =>
            (((((C1 ^ 2 * Real.exp (-(2 * a) * t) + C2 ^ 2 * Real.exp (-(2 * b) * t)) +
              C3 ^ 2 * (t ^ 2 * Real.exp (-(2 * b) * t))) +
              (2 * C1 * C2) * Real.exp (-(a + b) * t)) +
              (2 * C1 * C3) * (t * Real.exp (-(a + b) * t))) +
              (2 * C2 * C3) * (t * Real.exp (-(2 * b) * t)))) := by
        funext t; rw [hpsp_eq t]
        have he1 : Real.exp (-a * t) * Real.exp (-a * t) = Real.exp (-(2 * a) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-b * t) * Real.exp (-b * t) = Real.exp (-(2 * b) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have he3 : Real.exp (-a * t) * Real.exp (-b * t) = Real.exp (-(a + b) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ((C1 * Real.exp (-a * t) + C2 * Real.exp (-b * t)) + C3 * (t * Real.exp (-b * t))) ^ 2
            = C1 ^ 2 * (Real.exp (-a * t) * Real.exp (-a * t)) +
              C2 ^ 2 * (Real.exp (-b * t) * Real.exp (-b * t)) +
              C3 ^ 2 * (t ^ 2 * (Real.exp (-b * t) * Real.exp (-b * t))) +
              (2 * C1 * C2) * (Real.exp (-a * t) * Real.exp (-b * t)) +
              (2 * C1 * C3) * (t * (Real.exp (-a * t) * Real.exp (-b * t))) +
              (2 * C2 * C3) * (t * (Real.exp (-b * t) * Real.exp (-b * t))) := by ring
          _ = _ := by rw [he1, he2, he3]
      have h2a : 0 < 2 * a := by positivity
      have h2b : 0 < 2 * b := by positivity
      have hab : 0 < a + b := by positivity
      have hi1 := (integrableOn_exp_neg_mul_Ioi h2a).const_mul (C1 ^ 2)
      have hi2 := (integrableOn_exp_neg_mul_Ioi h2b).const_mul (C2 ^ 2)
      have hi3 := (integrableOn_pow_mul_exp_neg_mul_Ioi 2 h2b).const_mul (C3 ^ 2)
      have hi4 := (integrableOn_exp_neg_mul_Ioi hab).const_mul (2 * C1 * C2)
      have hi5 := (integrableOn_mul_exp_neg_mul_Ioi hab).const_mul (2 * C1 * C3)
      have hi6 := (integrableOn_mul_exp_neg_mul_Ioi h2b).const_mul (2 * C2 * C3)
      have hi12 : MeasureTheory.IntegrableOn
          (fun t : ℝ => C1 ^ 2 * Real.exp (-(2 * a) * t) + C2 ^ 2 * Real.exp (-(2 * b) * t))
          (Set.Ioi 0) MeasureTheory.volume := hi1.add hi2
      have hi123 : MeasureTheory.IntegrableOn
          (fun t : ℝ => (C1 ^ 2 * Real.exp (-(2 * a) * t) + C2 ^ 2 * Real.exp (-(2 * b) * t)) +
            C3 ^ 2 * (t ^ 2 * Real.exp (-(2 * b) * t)))
          (Set.Ioi 0) MeasureTheory.volume := hi12.add hi3
      have hi1234 : MeasureTheory.IntegrableOn
          (fun t : ℝ => ((C1 ^ 2 * Real.exp (-(2 * a) * t) + C2 ^ 2 * Real.exp (-(2 * b) * t)) +
            C3 ^ 2 * (t ^ 2 * Real.exp (-(2 * b) * t))) +
            (2 * C1 * C2) * Real.exp (-(a + b) * t))
          (Set.Ioi 0) MeasureTheory.volume := hi123.add hi4
      have hi12345 : MeasureTheory.IntegrableOn
          (fun t : ℝ => (((C1 ^ 2 * Real.exp (-(2 * a) * t) + C2 ^ 2 * Real.exp (-(2 * b) * t)) +
            C3 ^ 2 * (t ^ 2 * Real.exp (-(2 * b) * t))) +
            (2 * C1 * C2) * Real.exp (-(a + b) * t)) +
            (2 * C1 * C3) * (t * Real.exp (-(a + b) * t)))
          (Set.Ioi 0) MeasureTheory.volume := hi1234.add hi5
      rw [hsq_eq,
          MeasureTheory.integral_add hi12345 hi6,
          MeasureTheory.integral_add hi1234 hi5,
          MeasureTheory.integral_add hi123 hi4,
          MeasureTheory.integral_add hi12 hi3,
          MeasureTheory.integral_add hi1 hi2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_exp_neg_mul_Ioi h2a, integral_exp_neg_mul_Ioi h2b,
          integral_sq_mul_exp_neg_mul_Ioi h2b, integral_exp_neg_mul_Ioi hab,
          integral_mul_exp_neg_mul_Ioi hab, integral_mul_exp_neg_mul_Ioi h2b]
      unfold alphaPSPMoment2
      simp only [C1, C2, C3, c0, a, b]
      have hsum_ne : tm + ts ≠ 0 := ne_of_gt (by positivity)
      rw [show 1 / ts - 1 / tm = (tm - ts) / (tm * ts) by field_simp [htmne, htsne]]
      field_simp [htmne, htsne, hsubne, hsum_ne]; ring
    refine ⟨hM1, hM2, ?_, ?_, ?_⟩
    · unfold alphaPSPMoment1 alphaPSPMoment2
      have hm1_ne : Real.exp 1 * A * Rm * ts ≠ 0 := by positivity
      have hsum_ne : tm + ts ≠ 0 := by positivity
      field_simp [hm1_ne, hsum_ne]
    · unfold alphaPSPMoment1 alphaPSPMoment2
      have hm1_ne : Real.exp 1 * A * Rm * ts ≠ 0 := by positivity
      have hsum_pos : 0 < tm + ts := by positivity
      rw [show ((Real.exp 1) ^ 2 * A ^ 2 * Rm ^ 2 * ts ^ 2 * (2 * tm + ts) / (4 * (tm + ts) ^ 2)) /
            (Real.exp 1 * A * Rm * ts) ^ 2 = (2 * tm + ts) / (4 * (tm + ts) ^ 2) by
          field_simp [hm1_ne, ne_of_gt hsum_pos],
          div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · intro Vthr Vres
      unfold externalDriveRateHz alphaPSPMoment1
      have hm1_ne : Real.exp 1 * A * Rm * ts ≠ 0 := by positivity
      field_simp [hm1_ne]
  · intro tm ts hts hlt
    obtain ⟨tStar, ht1, ht2, _, ht3, ht4, ht5⟩ := alphaPSPKernel_peak_exists_full tm ts hts hlt
    exact ⟨tStar, ht1, ht2, ht3, ht4, ht5⟩
  · obtain ⟨tStar, htStar_pos, htStar_eq, hneg_after, hd_star, hpeak_val, hmax⟩ :=
      alphaPSPKernel_peak_exists_full 20 (1 / 2) (by norm_num) (by norm_num)
    refine ⟨tStar, htStar_pos, hd_star, hmax, ?_⟩
    dsimp only
    have hexp_neg92 : Real.exp (-(9 / 2)) < 10 / 897 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := exp_nine_halves_gt; linarith
    have hlow_at : (6 / 5 : ℝ) < 20 * alphaPSPKernel 20 (1 / 2) (11 / 4) := by
      have hrew : 20 * alphaPSPKernel 20 (1 / 2) (11 / 4) =
          (800 / 1521 : ℝ) * Real.exp (69 / 80) - (5090 / 1521 : ℝ) * Real.exp (-(9 / 2)) := by
        unfold alphaPSPKernel alphaPSP
        have he1 : Real.exp 1 * Real.exp (-(11 / 4 : ℝ) / 20) = Real.exp (69 / 80) := by
          rw [← Real.exp_add]; congr 1; norm_num
        have he2 : Real.exp 1 * Real.exp (-(11 / 4 : ℝ) / (1 / 2)) = Real.exp (-(9 / 2)) := by
          rw [← Real.exp_add]; congr 1; norm_num
        calc 20 * ((1 * 1 * Real.exp 1) / (20 * (1 / 2)) *
              ((Real.exp (-(11 / 4 : ℝ) / 20) - Real.exp (-(11 / 4 : ℝ) / (1 / 2))) /
                (1 / (1 / 2 : ℝ) - 1 / 20) ^ 2 -
                (11 / 4 : ℝ) * Real.exp (-(11 / 4 : ℝ) / (1 / 2)) / (1 / (1 / 2 : ℝ) - 1 / 20)))
            = (800 / 1521 : ℝ) * (Real.exp 1 * Real.exp (-(11 / 4 : ℝ) / 20)) -
              (5090 / 1521 : ℝ) * (Real.exp 1 * Real.exp (-(11 / 4 : ℝ) / (1 / 2))) := by ring
          _ = _ := by rw [he1, he2]
      rw [hrew]
      have hexp69 : (236 / 100 : ℝ) < Real.exp (69 / 80) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 69 / 80) 5
        simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
      linarith
    have hgain_gt : (6 / 5 : ℝ) < 20 * alphaPSPKernel 20 (1 / 2) tStar := by
      linarith [hmax (11 / 4) (by norm_num)]
    have hexp429 : Real.exp (429 / 80) < 431 / 2 := by
      have hneg := exp_neg_ge_quintic (by norm_num : (0 : ℝ) ≤ 429 / 640)
      have hden_gt : (511 / 1000 : ℝ) < Real.exp (-(429 / 640)) := by linarith
      have hexp1 : Real.exp (429 / 640) < 1000 / 511 := by
        rw [Real.exp_neg] at hden_gt
        have hlt := (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp hden_gt
        norm_num at hlt ⊢; exact hlt
      have hpow : (Real.exp (429 / 640)) ^ 8 < (1000 / 511 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ hexp1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (429 / 640) = 429 / 80 by norm_num] at hpow
      norm_num at hpow; linarith
    have htStar_gt : (11 / 4 : ℝ) < tStar := by
      by_contra hle
      push Not at hle
      have hpos11 : 0 < 1 + (20 / (1 / 2 : ℝ)) * (1 / (1 / 2 : ℝ) - 1 / 20) * (11 / 4) -
          Real.exp ((1 / (1 / 2 : ℝ) - 1 / 20) * (11 / 4)) := by
        have harg : (1 / (1 / 2 : ℝ) - 1 / 20) * (11 / 4) = 429 / 80 := by norm_num
        rw [harg]; linarith
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [← heq] at hpos11; linarith
      · linarith [hneg_after (11 / 4) hlt']
    have hgain_lt : 20 * alphaPSPKernel 20 (1 / 2) tStar < 123 / 100 := by
      rw [hpeak_val]
      have hd_u : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x * Real.exp (1 - x))
          ((1 - u) * Real.exp (1 - u)) u := fun u => by
        have he : HasDerivAt (fun x : ℝ => Real.exp (1 - x)) (-Real.exp (1 - u)) u :=
          ((Real.hasDerivAt_exp (1 - u)).comp u
            ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u))).congr_deriv (by ring)
        exact ((hasDerivAt_id' u).fun_mul he).congr_deriv (by ring)
      have hanti : AntitoneOn (fun u : ℝ => u * Real.exp (1 - u)) (Set.Ici 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 1) (by fun_prop)
          (fun u _ => (hd_u u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hd_u u).deriv]
            have hu1 : 1 < u := by simpa [interior_Ici] using hu
            exact le_of_lt (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)))
      have hle_val := hanti (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 11 / 2))
        (Set.mem_Ici.mpr (by linarith : (1 : ℝ) ≤ tStar / (1 / 2 : ℝ)))
        (by linarith : (11 / 2 : ℝ) ≤ tStar / (1 / 2 : ℝ))
      dsimp only at hle_val
      rw [show (11 / 2 : ℝ) * Real.exp (1 - 11 / 2) = (11 / 2 : ℝ) * Real.exp (-(9 / 2)) by
        congr 2; norm_num] at hle_val
      nlinarith
    have hgain_pos : 0 < 20 * alphaPSPKernel 20 (1 / 2) tStar := by linarith
    refine ⟨hgain_gt, hgain_lt, ?_, ?_, by linarith, by linarith, by linarith, by linarith⟩
    · rw [div_lt_iff₀ hgain_pos]; linarith
    · rw [div_lt_iff₀ hgain_pos]; linarith

/-! ## Gaussian tail and error function helpers (Theorems 2, 3, 4) -/

private lemma integral_exp_neg_half_sq :
    ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have hrew : (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) := by funext x; congr 1; ring
  rw [hrew] at h
  rw [h]; congr 1; ring

private lemma integrable_exp_neg_half_sq :
    MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) MeasureTheory.volume :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (Filter.Eventually.of_forall fun x => congrArg Real.exp (by ring))

private lemma integral_Ioi_zero_exp_neg_half_sq :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2) / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi integrable_exp_neg_half_sq
  rw [Set.compl_Ioi, MeasureTheory.integral_Iic_eq_integral_Iio, integral_exp_neg_half_sq] at hsplit
  have hsym : ∫ x in Set.Iio (0 : ℝ), Real.exp (-(x ^ 2) / 2) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2) / 2) := by
    have hmp := MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) (Set.Ioi (0 : ℝ))
    rw [hpre] at h1
    simpa [neg_sq] using h1
  linarith

private lemma integral_Ioi_exp_neg_half_sq (z : ℝ) :
    ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2) =
      Real.sqrt (2 * Real.pi) / 2 - ∫ x in (0 : ℝ)..z, Real.exp (-(x ^ 2) / 2) := by
  have hint := integrable_exp_neg_half_sq
  by_cases hz : 0 ≤ z
  · have hadd := MeasureTheory.setIntegral_union (s := Set.Ioc (0 : ℝ) z) (t := Set.Ioi z)
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [Set.Ioc_union_Ioi_eq_Ioi hz, integral_Ioi_zero_exp_neg_half_sq,
        ← intervalIntegral.integral_of_le hz] at hadd
    linarith
  · push Not at hz
    have hle : z ≤ 0 := le_of_lt hz
    have hadd := MeasureTheory.setIntegral_union (s := Set.Ioc z (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [Set.Ioc_union_Ioi_eq_Ioi hle, integral_Ioi_zero_exp_neg_half_sq,
        ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_symm 0 z] at hadd
    linarith

private lemma gaussTail_eq_half_one_sub_erf (z : ℝ) :
    gaussTail z = (1 / 2 : ℝ) * (1 - errorFunc (z / Real.sqrt 2)) := by
  unfold gaussTail errorFunc
  rw [integral_Ioi_exp_neg_half_sq z]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hsub : ∫ x in (0 : ℝ)..z, Real.exp (-(x ^ 2) / 2) =
      Real.sqrt 2 * ∫ t in (0 : ℝ)..(z / Real.sqrt 2), Real.exp (-(t ^ 2)) := by
    have hcomp := (intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => Real.exp (-(u ^ 2))) (a := 0) (b := z) (c := (Real.sqrt 2)⁻¹))
      (inv_ne_zero (ne_of_gt hsq2))
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
    rw [show (Real.sqrt 2)⁻¹ * z = z / Real.sqrt 2 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    congr 1; rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hsub, hsq2pi]
  field_simp [ne_of_gt hsq2, ne_of_gt hsqpi]

private lemma errorFunc_neg (u : ℝ) : errorFunc (-u) = -errorFunc u := by
  unfold errorFunc
  have hcomp := intervalIntegral.integral_comp_neg (fun x : ℝ => Real.exp (-(x ^ 2))) (a := (0 : ℝ)) (b := u)
  simp only [neg_zero, neg_sq] at hcomp
  rw [intervalIntegral.integral_symm (-u) 0, ← hcomp]
  ring

private lemma hasDerivAt_gaussTail (z : ℝ) :
    HasDerivAt gaussTail (-(1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2)) z := by
  have hfn : gaussTail = fun y : ℝ =>
      (1 / Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (2 * Real.pi) / 2 - ∫ x in (0 : ℝ)..y, Real.exp (-(x ^ 2) / 2)) := by
    funext y; unfold gaussTail; rw [integral_Ioi_exp_neg_half_sq y]
  rw [hfn]
  have hcont : Continuous (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) := by fun_prop
  have hd_int := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 z)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  exact (((hasDerivAt_const z (Real.sqrt (2 * Real.pi) / 2)).fun_sub hd_int).const_mul
    (1 / Real.sqrt (2 * Real.pi))).congr_deriv (by ring)

private lemma gaussTail_strictAnti : StrictAnti gaussTail :=
  strictAnti_of_deriv_neg (fun z => by
    rw [(hasDerivAt_gaussTail z).deriv]
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp : 0 < Real.exp (-(z ^ 2) / 2) := Real.exp_pos _
    have : 0 < (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2) := by positivity
    linarith)

private lemma gaussTail_zero : gaussTail 0 = 1 / 2 := by
  unfold gaussTail; rw [integral_Ioi_zero_exp_neg_half_sq]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hne]

private lemma gaussTail_neg (z : ℝ) : gaussTail (-z) = 1 - gaussTail z := by
  rw [gaussTail_eq_half_one_sub_erf (-z), gaussTail_eq_half_one_sub_erf z,
      neg_div, errorFunc_neg]; ring

private lemma gaussTail_pos (z : ℝ) : 0 < gaussTail z := by
  unfold gaussTail
  have h1 : 0 < 1 / Real.sqrt (2 * Real.pi) := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hle : ∫ x in Set.Ioc z (z + 1), Real.exp (-(x ^ 2) / 2) ≤
      ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2) :=
    MeasureTheory.setIntegral_mono_set integrable_exp_neg_half_sq.integrableOn
      (Filter.Eventually.of_forall fun x => le_of_lt (Real.exp_pos _))
      (Filter.Eventually.of_forall (fun x hx => hx.1))
  have hpos_int : 0 < ∫ x in Set.Ioc z (z + 1), Real.exp (-(x ^ 2) / 2) := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.integral_pos (by linarith)
      (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x ^ 2) / 2))).continuousOn
      (fun x _ => le_of_lt (Real.exp_pos _))
      ⟨z, Set.left_mem_Icc.mpr (by linarith), Real.exp_pos _⟩
  exact mul_pos h1 (lt_of_lt_of_le hpos_int hle)

private lemma gaussTail_lt_one (z : ℝ) : gaussTail z < 1 := by
  have := gaussTail_pos (-z); rw [gaussTail_neg] at this; linarith

private lemma gaussTail_mills_lt {z : ℝ} (hz : 0 < z) :
    gaussTail z < (1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2) := by
  have hd_g : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(1 / z) * Real.exp (-(t ^ 2) / 2))
      ((x / z) * Real.exp (-(x ^ 2) / 2)) x := fun x => by
    have hsq : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
    exact (((Real.hasDerivAt_exp (-(x ^ 2) / 2)).comp x hsq).const_mul (-(1 / z))).congr_deriv
      (by ring)
  have ht_g : Filter.Tendsto (fun x : ℝ => -(1 / z) * Real.exp (-(x ^ 2) / 2)) Filter.atTop (nhds 0) := by
    have hneg := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : (-1 / 2 : ℝ) < 0)
    have ht1 : Filter.Tendsto (fun x : ℝ => -(x ^ 2) / 2) Filter.atTop Filter.atBot :=
      hneg.congr (fun x => by ring)
    simpa using (Real.tendsto_exp_atBot.comp ht1).const_mul (-(1 / z))
  have hpos_g' : ∀ x ∈ Set.Ioi z, 0 ≤ (x / z) * Real.exp (-(x ^ 2) / 2) := fun x hx => by
    have hx0 : 0 < x := lt_trans hz hx
    positivity
  have hdom_int : ∫ x in Set.Ioi z, (x / z) * Real.exp (-(x ^ 2) / 2) =
      (1 / z) * Real.exp (-(z ^ 2) / 2) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd_g x) hpos_g' ht_g]
    ring
  have hdom_intble : MeasureTheory.IntegrableOn
      (fun x : ℝ => (x / z) * Real.exp (-(x ^ 2) / 2)) (Set.Ioi z) MeasureTheory.volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd_g x) hpos_g' ht_g
  have hdiff_pos : 0 < ∫ x in Set.Ioi z,
      ((x / z) * Real.exp (-(x ^ 2) / 2) - Real.exp (-(x ^ 2) / 2)) := by
    have hdiff_int : MeasureTheory.IntegrableOn
        (fun x : ℝ => (x / z) * Real.exp (-(x ^ 2) / 2) - Real.exp (-(x ^ 2) / 2))
        (Set.Ioi z) MeasureTheory.volume :=
      hdom_intble.sub integrable_exp_neg_half_sq.integrableOn
    have hle := MeasureTheory.setIntegral_mono_set hdiff_int
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
        simp only [Pi.zero_apply]
        have hxz : 1 < x / z := (one_lt_div hz).mpr hx
        have hex : 0 < Real.exp (-(x ^ 2) / 2) := Real.exp_pos _
        nlinarith)
      (Filter.Eventually.of_forall (fun (x : ℝ) (hx : x ∈ Set.Ioc (z + 1) (z + 2)) =>
        lt_trans (by linarith : z < z + 1) hx.1))
    have hpos_sub : 0 < ∫ x in Set.Ioc (z + 1) (z + 2),
        ((x / z) * Real.exp (-(x ^ 2) / 2) - Real.exp (-(x ^ 2) / 2)) := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_pos (by linarith)
        (by fun_prop : Continuous (fun x : ℝ => (x / z) * Real.exp (-(x ^ 2) / 2) -
          Real.exp (-(x ^ 2) / 2))).continuousOn
        (fun x hx => by
          have hxz : 1 < x / z := (one_lt_div hz).mpr (by linarith [hx.1])
          have hex : 0 < Real.exp (-(x ^ 2) / 2) := Real.exp_pos _
          nlinarith)
        ⟨z + 1, Set.left_mem_Icc.mpr (by linarith), by
          have hxz : 1 < (z + 1) / z := (one_lt_div hz).mpr (by linarith)
          have hex : 0 < Real.exp (-((z + 1) ^ 2) / 2) := Real.exp_pos _
          nlinarith⟩
    exact lt_of_lt_of_le hpos_sub hle
  rw [MeasureTheory.integral_sub hdom_intble integrable_exp_neg_half_sq.integrableOn,
      hdom_int] at hdiff_pos
  unfold gaussTail
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2)
      < (1 / Real.sqrt (2 * Real.pi)) * ((1 / z) * Real.exp (-(z ^ 2) / 2)) :=
        mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hpi)
    _ = (1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2) := by ring

private lemma gaussTail_lt_inv_pow_four {z : ℝ} (hz : 0 < z) :
    gaussTail z < 1 / z ^ 4 := by
  have hm := gaussTail_mills_lt hz
  have hexp_ge : z ^ 3 / 2 < Real.exp (z ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hq : z ^ 3 / 2 ≤ z ^ 2 / 2 + (z ^ 2 / 2) ^ 2 / 2 := by
      have hnn : 0 ≤ (z ^ 2 / 8) * (z - 2) ^ 2 := by positivity
      linarith [show (z ^ 2 / 2) ^ 2 / 2 + z ^ 2 / 2 - z ^ 3 / 2 = (z ^ 2 / 8) * (z - 2) ^ 2 by ring]
    linarith
  have hexp_neg : Real.exp (-(z ^ 2) / 2) < 2 / z ^ 3 := by
    rw [show -(z ^ 2) / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
    have : (2 / z ^ 3)⁻¹ = z ^ 3 / 2 := by field_simp
    rw [this]; exact hexp_ge
  have hsq2pi : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  calc gaussTail z
      < (1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2) := hm
    _ < (1 / (Real.sqrt (2 * Real.pi) * z)) * (2 / z ^ 3) :=
        mul_lt_mul_of_pos_left hexp_neg (by positivity)
    _ < (1 / (2 * z)) * (2 / z ^ 3) :=
        mul_lt_mul_of_pos_right
          (one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_right hsq2pi hz))
          (by positivity)
    _ = 1 / z ^ 4 := by field_simp [ne_of_gt hz]

private lemma gaussTail_ge_half_one_sub {z : ℝ} (hz : 0 ≤ z) :
    (1 / 2 : ℝ) * (1 - z) ≤ gaussTail z := by
  rw [gaussTail_eq_half_one_sub_erf z]
  unfold errorFunc
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hint_le : ∫ x in (0 : ℝ)..(z / Real.sqrt 2), Real.exp (-(x ^ 2)) ≤ z / Real.sqrt 2 := by
    have hcont : Continuous (fun x : ℝ => Real.exp (-(x ^ 2))) := by fun_prop
    have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (div_nonneg hz (le_of_lt hsq2))
      (hcont.intervalIntegrable 0 (z / Real.sqrt 2))
      (continuous_const.intervalIntegrable 0 (z / Real.sqrt 2))
      (fun x _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    simpa using h1
  have hcoef : 2 / Real.sqrt Real.pi * (z / Real.sqrt 2) ≤ z := by
    have hsq_le : Real.sqrt 2 ≤ Real.sqrt Real.pi :=
      Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hprod : (2 : ℝ) ≤ Real.sqrt Real.pi * Real.sqrt 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hfac : 2 / (Real.sqrt Real.pi * Real.sqrt 2) ≤ 1 := (div_le_one (by positivity)).mpr hprod
    calc 2 / Real.sqrt Real.pi * (z / Real.sqrt 2)
        = (2 / (Real.sqrt Real.pi * Real.sqrt 2)) * z := by ring
      _ ≤ 1 * z := mul_le_mul_of_nonneg_right hfac hz
      _ = z := one_mul z
  have h2 := le_trans (mul_le_mul_of_nonneg_left hint_le (by positivity)) hcoef
  linarith

private lemma tendsto_gaussTail_atTop :
    Filter.Tendsto gaussTail Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun z => le_of_lt (gaussTail_pos z)) ?_
    tendsto_inv_atTop_zero
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with z hz
  have hz_pos : 0 < z := by linarith
  have h1 := gaussTail_lt_inv_pow_four hz_pos
  have h2 : 1 / z ^ 4 ≤ z⁻¹ := by
    rw [one_div, inv_le_inv₀ (by positivity) hz_pos]
    have hsq : 1 ≤ z ^ 3 := one_le_pow₀ hz
    nlinarith
  exact le_trans (le_of_lt h1) h2

private lemma integral_Ioi_gaussian_shifted (a mu sig : ℝ) (hsig : 0 < sig) :
    ∫ v in Set.Ioi a, Real.exp (-((v - mu) ^ 2) / (2 * sig ^ 2)) =
      Real.sqrt (2 * Real.pi) * sig * gaussTail ((a - mu) / sig) := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun v => -(Real.sqrt (2 * Real.pi) * sig) * gaussTail ((v - mu) / sig))
    (g' := fun v => Real.exp (-((v - mu) ^ 2) / (2 * sig ^ 2))) (a := a) (l := 0)
    (fun v _ => by
      have hlin : HasDerivAt (fun x : ℝ => (x - mu) / sig) (1 / sig) v :=
        (((hasDerivAt_id' v).sub_const mu).div_const sig).congr_deriv (by ring)
      have hcomp := ((hasDerivAt_gaussTail ((v - mu) / sig)).comp v hlin).const_mul
        (-(Real.sqrt (2 * Real.pi) * sig))
      refine hcomp.congr_deriv ?_
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hsig_ne : sig ≠ 0 := ne_of_gt hsig
      rw [show -(((v - mu) / sig) ^ 2) / 2 = -((v - mu) ^ 2) / (2 * sig ^ 2) by
        rw [div_pow]; field_simp [hsig_ne]]
      field_simp [hpi_ne, hsig_ne])
    (fun v _ => le_of_lt (Real.exp_pos _))
    (by
      have hlin : Filter.Tendsto (fun v : ℝ => (v - mu) / sig) Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hsig
      simpa using (tendsto_gaussTail_atTop.comp hlin).const_mul (-(Real.sqrt (2 * Real.pi) * sig)))
  rw [h]; ring

private lemma integral_Iic_gaussian_shifted (lam nu0 sig : ℝ) (hsig : 0 < sig) :
    ∫ nu in Set.Iic lam, Real.exp (-((nu - nu0) ^ 2) / (2 * sig ^ 2)) =
      Real.sqrt (2 * Real.pi) * sig * gaussTail ((nu0 - lam) / sig) := by
  have hint : MeasureTheory.Integrable
      (fun nu : ℝ => Real.exp (-((nu - nu0) ^ 2) / (2 * sig ^ 2))) MeasureTheory.volume :=
    ((integrable_exp_neg_mul_sq (show 0 < 1 / (2 * sig ^ 2) by positivity)).comp_sub_right nu0).congr
      (Filter.Eventually.of_forall fun nu => congrArg Real.exp (by ring))
  have hd_H : ∀ v : ℝ, HasDerivAt
      (fun x : ℝ => (Real.sqrt (2 * Real.pi) * sig) * gaussTail ((nu0 - x) / sig))
      (Real.exp (-((v - nu0) ^ 2) / (2 * sig ^ 2))) v := fun v => by
    have hlin : HasDerivAt (fun x : ℝ => (nu0 - x) / sig) (-(1 / sig)) v :=
      (((hasDerivAt_const v nu0).fun_sub (hasDerivAt_id' v)).div_const sig).congr_deriv (by ring)
    refine (((hasDerivAt_gaussTail ((nu0 - v) / sig)).comp v hlin).const_mul
      (Real.sqrt (2 * Real.pi) * sig)).congr_deriv ?_
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hsig_ne : sig ≠ 0 := ne_of_gt hsig
    rw [show -(((nu0 - v) / sig) ^ 2) / 2 = -((v - nu0) ^ 2) / (2 * sig ^ 2) by
      rw [div_pow]; field_simp [hsig_ne]; ring]
    field_simp [hpi_ne, hsig_ne]
  have h := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto
    (f := fun v => (Real.sqrt (2 * Real.pi) * sig) * gaussTail ((nu0 - v) / sig))
    (f' := fun v => Real.exp (-((v - nu0) ^ 2) / (2 * sig ^ 2))) (a := lam) (m := 0)
    (hd_H lam).continuousAt.continuousWithinAt
    (fun v _ => hd_H v) hint.integrableOn
    (by
      have hlin : Filter.Tendsto (fun v : ℝ => (nu0 - v) / sig) Filter.atBot Filter.atTop :=
        (((tendsto_const_nhds (x := nu0)).add_atTop Filter.tendsto_neg_atBot_atTop).atTop_div_const hsig).congr
          (fun v => by ring)
      simpa using (tendsto_gaussTail_atTop.comp hlin).const_mul (Real.sqrt (2 * Real.pi) * sig))
  rw [h, sub_zero]

/-! ## Theorem 2: Abeles mean-field transfer, Eq. (21) derivative, and saddle-node bistability -/

private lemma abelesTransfer_eq_gaussTail (Vthr r c1 c2 nu : ℝ) :
    abelesTransfer Vthr r c1 c2 nu =
      r * gaussTail ((Vthr - c1 * nu) / Real.sqrt (c2 * nu)) := by
  unfold abelesTransfer abelesQ
  rw [gaussTail_eq_half_one_sub_erf]
  congr 3; ring

private lemma hasDerivAt_abelesTransfer (Vthr r c1 c2 nu : ℝ) (hc2 : 0 < c2) (hnu : 0 < nu) :
    HasDerivAt (abelesTransfer Vthr r c1 c2) (abelesTransferDerivEq21 Vthr r c1 c2 nu) nu := by
  have heq : abelesTransfer Vthr r c1 c2 =
      fun x => r * gaussTail ((Vthr - c1 * x) / Real.sqrt (c2 * x)) :=
    funext (abelesTransfer_eq_gaussTail Vthr r c1 c2)
  rw [heq]
  have hc2nu : 0 < c2 * nu := mul_pos hc2 hnu
  have hsq_pos : 0 < Real.sqrt (c2 * nu) := Real.sqrt_pos.mpr hc2nu
  have hsq_ne : Real.sqrt (c2 * nu) ≠ 0 := ne_of_gt hsq_pos
  have hnum : HasDerivAt (fun x : ℝ => Vthr - c1 * x) (-c1) nu :=
    ((hasDerivAt_const nu Vthr).fun_sub ((hasDerivAt_id' nu).const_mul c1)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => Real.sqrt (c2 * x)) (c2 / (2 * Real.sqrt (c2 * nu))) nu :=
    ((Real.hasDerivAt_sqrt (ne_of_gt hc2nu)).comp nu ((hasDerivAt_id' nu).const_mul c2)).congr_deriv
      (by ring)
  have hcomp := ((hasDerivAt_gaussTail ((Vthr - c1 * nu) / Real.sqrt (c2 * nu))).comp nu
    (hnum.fun_div hden hsq_ne)).const_mul r
  refine hcomp.congr_deriv ?_
  unfold abelesTransferDerivEq21
  dsimp only
  have hsq2 : (Real.sqrt (c2 * nu)) ^ 2 = c2 * nu := Real.sq_sqrt (le_of_lt hc2nu)
  have hsq8 : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt (2 * Real.pi) := by
    rw [show (8 * Real.pi : ℝ) = 4 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num)]; norm_num
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [show -(((Vthr - c1 * nu) / Real.sqrt (c2 * nu)) ^ 2) / 2 =
        -((Vthr - c1 * nu) ^ 2) / (2 * (Real.sqrt (c2 * nu)) ^ 2) by rw [div_pow]; ring, hsq8]
  have hnum_simp :
      (-c1 * Real.sqrt (c2 * nu) - (Vthr - c1 * nu) * (c2 / (2 * Real.sqrt (c2 * nu)))) /
        (Real.sqrt (c2 * nu)) ^ 2 =
      -(c1 * nu + Vthr) / (2 * nu * Real.sqrt (c2 * nu)) := by
    field_simp [hsq_ne, ne_of_gt hnu, ne_of_gt hc2]
    rw [hsq2]; ring
  rw [hnum_simp]
  field_simp [hpi_ne, hsq_ne, ne_of_gt hnu]

theorem solution_abeles_mean_field_non_monotonic_transfer_and_bifurcation :
    StatementAbelesMeanFieldNonMonotonicTransferAndBifurcation := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Vthr mu sig hsig
    constructor
    · rw [integral_Ioi_gaussian_shifted Vthr mu sig hsig]
      have hne : Real.sqrt (2 * Real.pi) * sig ≠ 0 :=
        mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) (ne_of_gt hsig)
      field_simp [hne]
    · unfold abelesQ; rw [gaussTail_eq_half_one_sub_erf]; congr 3; ring
  · intro cE gamma g J I1 nu hcE hgamma hJ hI1 hnu
    unfold campbellMean
    have hfac : 0 < cE * J * I1 * nu := by positivity
    rw [show cE * (1 - gamma * g) * J * I1 * nu = (1 - gamma * g) * (cE * J * I1 * nu) by ring,
        mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · linarith
      · rw [div_lt_iff₀ hgamma]; linarith
    · intro hlt; right; refine ⟨?_, hfac⟩
      have := (div_lt_iff₀ hgamma).mp hlt; linarith
  · intro Vthr r c1 c2 nu hc2 hnu
    exact hasDerivAt_abelesTransfer Vthr r c1 c2 nu hc2 hnu
  · intro Vthr r c1 c2 hVthr hr hc1 hc2
    dsimp only
    set nuStar := Vthr / (-c1)
    have hmc1 : 0 < -c1 := by linarith
    have hnuStar_pos : 0 < nuStar := div_pos hVthr hmc1
    have hmuStar : c1 * nuStar = -Vthr := by
      simp only [nuStar]; field_simp [ne_of_lt hc1]
    have hd_zero : abelesTransferDerivEq21 Vthr r c1 c2 nuStar = 0 := by
      unfold abelesTransferDerivEq21; dsimp only; rw [hmuStar]; simp
    have hcont_pos : ContinuousOn (abelesTransfer Vthr r c1 c2) (Set.Ioi 0) :=
      fun x hx => (hasDerivAt_abelesTransfer Vthr r c1 c2 x hc2 hx).continuousAt.continuousWithinAt
    have hinc : ∀ nu1 nu2 : ℝ, 0 < nu1 → nu1 < nu2 → nu2 ≤ nuStar →
        abelesTransfer Vthr r c1 c2 nu1 < abelesTransfer Vthr r c1 c2 nu2 := by
      intro nu1 nu2 h1 h12 h2s
      have hmono : StrictMonoOn (abelesTransfer Vthr r c1 c2) (Set.Icc nu1 nu2) :=
        strictMonoOn_of_deriv_pos (convex_Icc nu1 nu2)
          (hcont_pos.mono (fun x hx => lt_of_lt_of_le h1 hx.1))
          (fun x hx => by
            have hx' : nu1 < x ∧ x < nu2 := by simpa [interior_Icc] using hx
            have hxpos : 0 < x := lt_trans h1 hx'.1
            rw [(hasDerivAt_abelesTransfer Vthr r c1 c2 x hc2 hxpos).deriv]
            unfold abelesTransferDerivEq21; dsimp only
            have hmu_gt : 0 < c1 * x + Vthr := by
              have hmul : -c1 * x < Vthr := (lt_div_iff₀' hmc1).mp (lt_of_lt_of_le hx'.2 h2s)
              linarith
            have hsq : 0 < Real.sqrt (c2 * x) := Real.sqrt_pos.mpr (mul_pos hc2 hxpos)
            have hsq8 : 0 < Real.sqrt (8 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
            positivity)
      exact hmono (Set.left_mem_Icc.mpr (le_of_lt h12)) (Set.right_mem_Icc.mpr (le_of_lt h12)) h12
    have hdec : ∀ nu1 nu2 : ℝ, nuStar ≤ nu1 → nu1 < nu2 →
        abelesTransfer Vthr r c1 c2 nu2 < abelesTransfer Vthr r c1 c2 nu1 := by
      intro nu1 nu2 h1s h12
      have hanti : StrictAntiOn (abelesTransfer Vthr r c1 c2) (Set.Icc nu1 nu2) :=
        strictAntiOn_of_deriv_neg (convex_Icc nu1 nu2)
          (hcont_pos.mono (fun x hx => lt_of_lt_of_le (lt_of_lt_of_le hnuStar_pos h1s) hx.1))
          (fun x hx => by
            have hx' : nu1 < x ∧ x < nu2 := by simpa [interior_Icc] using hx
            have hxpos : 0 < x := lt_trans (lt_of_lt_of_le hnuStar_pos h1s) hx'.1
            rw [(hasDerivAt_abelesTransfer Vthr r c1 c2 x hc2 hxpos).deriv]
            unfold abelesTransferDerivEq21; dsimp only
            have hmu_lt : c1 * x + Vthr < 0 := by
              have hmul : Vthr < -c1 * x := (div_lt_iff₀' hmc1).mp (lt_of_le_of_lt h1s hx'.1)
              linarith
            have hsq : 0 < Real.sqrt (c2 * x) := Real.sqrt_pos.mpr (mul_pos hc2 hxpos)
            have hsq8 : 0 < Real.sqrt (8 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
            exact mul_neg_of_neg_of_pos
              (mul_neg_of_pos_of_neg (div_pos hr hxpos)
                (div_neg_of_neg_of_pos hmu_lt (mul_pos hsq8 hsq)))
              (Real.exp_pos _))
      exact hanti (Set.left_mem_Icc.mpr (le_of_lt h12)) (Set.right_mem_Icc.mpr (le_of_lt h12)) h12
    refine ⟨hnuStar_pos, hmuStar, hd_zero, hinc, hdec, ?_⟩
    intro nu hnu
    rcases lt_trichotomy nu nuStar with hlt | heq | hgt
    · exact le_of_lt (hinc nu nuStar hnu hlt (le_refl _))
    · rw [heq]
    · exact le_of_lt (hdec nuStar nu (le_refl _) hgt)
  · intro Vthr r K1 K2 hVthr hr hK1 hK2
    constructor
    · intro J hJ hJsmall nu hnu
      rw [abelesTransfer_eq_gaussTail]
      set z := (Vthr - -(K1 * J) * nu) / Real.sqrt (K2 * J ^ 2 * nu)
      have hz_pos : 0 < z := div_pos (by nlinarith [mul_pos (mul_pos hK1 hJ) hnu])
        (Real.sqrt_pos.mpr (by positivity))
      have hgtail := gaussTail_lt_inv_pow_four hz_pos
      have hz4_eq : z ^ 4 = (Vthr + K1 * J * nu) ^ 4 / (K2 * J ^ 2 * nu) ^ 2 := by
        simp only [z]
        rw [div_pow, show (Real.sqrt (K2 * J ^ 2 * nu)) ^ 4 =
          ((Real.sqrt (K2 * J ^ 2 * nu)) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
        congr 1; ring
      have hbinom : 4 * Vthr ^ 3 * (K1 * J * nu) < (Vthr + K1 * J * nu) ^ 4 := by
        have h1 : 0 < Vthr ^ 4 + 6 * Vthr ^ 2 * (K1 * J * nu) ^ 2 +
            4 * Vthr * (K1 * J * nu) ^ 3 + (K1 * J * nu) ^ 4 := by positivity
        linarith [show (Vthr + K1 * J * nu) ^ 4 =
          Vthr ^ 4 + 4 * Vthr ^ 3 * (K1 * J * nu) + 6 * Vthr ^ 2 * (K1 * J * nu) ^ 2 +
            4 * Vthr * (K1 * J * nu) ^ 3 + (K1 * J * nu) ^ 4 by ring]
      have hnu_z4 : 4 * Vthr ^ 3 * K1 / (J ^ 3 * K2 ^ 2) < nu * z ^ 4 := by
        rw [hz4_eq, show 4 * Vthr ^ 3 * K1 / (J ^ 3 * K2 ^ 2) =
            nu * (4 * Vthr ^ 3 * (K1 * J * nu)) / (K2 * J ^ 2 * nu) ^ 2 by
          field_simp [ne_of_gt hJ, ne_of_gt hK2, ne_of_gt hnu],
          show nu * ((Vthr + K1 * J * nu) ^ 4 / (K2 * J ^ 2 * nu) ^ 2) =
            nu * (Vthr + K1 * J * nu) ^ 4 / (K2 * J ^ 2 * nu) ^ 2 by ring]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hbinom hnu) (by positivity)
      have hr_lt : r < nu * z ^ 4 := by
        have hJ3 : r * J ^ 3 * K2 ^ 2 < 4 * Vthr ^ 3 * K1 := by
          have := (lt_div_iff₀ (by positivity : 0 < r * K2 ^ 2)).mp hJsmall; linarith
        exact lt_trans ((lt_div_iff₀ (by positivity : 0 < J ^ 3 * K2 ^ 2)).mpr (by linarith)) hnu_z4
      calc r * gaussTail z < r * (1 / z ^ 4) := mul_lt_mul_of_pos_left hgtail hr
        _ = r / z ^ 4 := by ring
        _ < nu := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    · intro J hJbig
      dsimp only
      have hJ_gt1 : 4 * Vthr / (r * K1) < J := lt_of_le_of_lt (le_max_left _ _) hJbig
      have hJ_gt2 : 16 * K1 * Vthr / K2 < J := lt_of_le_of_lt (le_max_right _ _) hJbig
      have hJ : 0 < J := lt_trans (by positivity) hJ_gt1
      set c1 := -(K1 * J)
      set c2 := K2 * J ^ 2
      have hc2 : 0 < c2 := by positivity
      set nuStar := Vthr / (K1 * J)
      have hnuStar_pos : 0 < nuStar := div_pos hVthr (mul_pos hK1 hJ)
      have hnuStar_lt_r4 : nuStar < r / 4 := by
        simp only [nuStar]
        rw [div_lt_div_iff₀ (mul_pos hK1 hJ) (by norm_num)]
        have := (div_lt_iff₀ (mul_pos hr hK1)).mp hJ_gt1; linarith
      have hzStar_lt : (Vthr - c1 * nuStar) / Real.sqrt (c2 * nuStar) < 1 / 2 := by
        have hnum : Vthr - c1 * nuStar = 2 * Vthr := by
          simp only [c1, nuStar]; field_simp [ne_of_gt hK1, ne_of_gt hJ]; ring
        rw [hnum, div_lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hc2 hnuStar_pos)) (by norm_num)]
        have hsq_gt : (4 * Vthr) ^ 2 < c2 * nuStar := by
          rw [show c2 * nuStar = K2 * J * Vthr / K1 by
            simp only [c2, nuStar]; field_simp [ne_of_gt hK1, ne_of_gt hJ], lt_div_iff₀ hK1]
          have := (div_lt_iff₀ hK2).mp hJ_gt2; nlinarith
        have hlt_sq : 4 * Vthr < Real.sqrt (c2 * nuStar) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * Vthr)]
          exact Real.sqrt_lt_sqrt (by positivity) hsq_gt
        linarith
      have hF_star_gt : nuStar < abelesTransfer Vthr r c1 c2 nuStar := by
        rw [abelesTransfer_eq_gaussTail]
        have hzStar_nn : 0 ≤ (Vthr - c1 * nuStar) / Real.sqrt (c2 * nuStar) := by
          rw [show Vthr - c1 * nuStar = 2 * Vthr by
            simp only [c1, nuStar]; field_simp [ne_of_gt hK1, ne_of_gt hJ]; ring]
          positivity
        have hgt := gaussTail_ge_half_one_sub hzStar_nn
        nlinarith
      set nuLo := min (nuStar / 2) (Vthr ^ 4 / (2 * r * c2 ^ 2))
      have hnuLo_pos : 0 < nuLo := lt_min (by linarith) (by positivity)
      have hnuLo_lt_star : nuLo < nuStar := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hF_lo_lt : abelesTransfer Vthr r c1 c2 nuLo < nuLo := by
        rw [abelesTransfer_eq_gaussTail]
        set zLo := (Vthr - c1 * nuLo) / Real.sqrt (c2 * nuLo)
        have hnum_ge : Vthr < Vthr - c1 * nuLo := by
          simp only [c1]; nlinarith [mul_pos (mul_pos hK1 hJ) hnuLo_pos]
        have hzLo_gt : Vthr / Real.sqrt (c2 * nuLo) < zLo :=
          div_lt_div_of_pos_right hnum_ge (Real.sqrt_pos.mpr (mul_pos hc2 hnuLo_pos))
        have hzLo_pos : 0 < zLo := lt_trans (by positivity) hzLo_gt
        have hzLo4 : Vthr ^ 4 / (c2 * nuLo) ^ 2 < zLo ^ 4 := by
          have h1 := pow_lt_pow_left₀ hzLo_gt (by positivity) (by norm_num : 4 ≠ 0)
          rw [div_pow, show (Real.sqrt (c2 * nuLo)) ^ 4 = ((Real.sqrt (c2 * nuLo)) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (by positivity)] at h1
          exact h1
        have hprod_lt : r < nuLo * zLo ^ 4 := by
          have hle_min : nuLo ≤ Vthr ^ 4 / (2 * r * c2 ^ 2) := min_le_right _ _
          have h1 : r * c2 ^ 2 * nuLo ≤ Vthr ^ 4 / 2 := by
            have := (le_div_iff₀ (by positivity : 0 < 2 * r * c2 ^ 2)).mp hle_min
            linarith
          have h2 : r < nuLo * (Vthr ^ 4 / (c2 * nuLo) ^ 2) := by
            rw [show nuLo * (Vthr ^ 4 / (c2 * nuLo) ^ 2) = Vthr ^ 4 / (c2 ^ 2 * nuLo) by
              field_simp [ne_of_gt hc2, ne_of_gt hnuLo_pos], lt_div_iff₀ (by positivity)]
            have hV4 : 0 < Vthr ^ 4 := by positivity
            linarith
          exact lt_trans h2 (mul_lt_mul_of_pos_left hzLo4 hnuLo_pos)
        calc r * gaussTail zLo < r * (1 / zLo ^ 4) :=
              mul_lt_mul_of_pos_left (gaussTail_lt_inv_pow_four hzLo_pos) hr
          _ = r / zLo ^ 4 := by ring
          _ < nuLo := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hF_r_lt : abelesTransfer Vthr r c1 c2 r < r := by
        rw [abelesTransfer_eq_gaussTail]
        nlinarith [gaussTail_lt_one ((Vthr - c1 * r) / Real.sqrt (c2 * r))]
      let g : ℝ → ℝ := fun nu => abelesTransfer Vthr r c1 c2 nu - nu
      have hF_cont : ContinuousOn (abelesTransfer Vthr r c1 c2) (Set.Ioi 0) :=
        fun x hx => (hasDerivAt_abelesTransfer Vthr r c1 c2 x hc2 hx).continuousAt.continuousWithinAt
      have hg_cont : ContinuousOn g (Set.Ioi 0) := hF_cont.sub continuous_id.continuousOn
      have h0_mem1 : (0 : ℝ) ∈ Set.Icc (g nuLo) (g nuStar) :=
        ⟨le_of_lt (by dsimp only [g]; linarith), le_of_lt (by dsimp only [g]; linarith)⟩
      obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc (le_of_lt hnuLo_lt_star)
        (hg_cont.mono (fun x hx => lt_of_lt_of_le hnuLo_pos hx.1)) h0_mem1
      have hlam_pos : 0 < lam := lt_of_lt_of_le hnuLo_pos hlam_mem.1
      have hlam_lt_star : lam < nuStar := by
        rcases eq_or_lt_of_le hlam_mem.2 with heq | hlt
        · subst heq; dsimp only [g] at hlam_eq; linarith
        · exact hlt
      have h0_mem2 : (0 : ℝ) ∈ Set.Icc (g r) (g nuStar) :=
        ⟨le_of_lt (by dsimp only [g]; linarith), le_of_lt (by dsimp only [g]; linarith)⟩
      obtain ⟨nu0, hnu0_mem, hnu0_eq⟩ := intermediate_value_Icc' (show nuStar ≤ r by linarith)
        (hg_cont.mono (fun x hx => lt_of_lt_of_le hnuStar_pos hx.1)) h0_mem2
      have hstar_lt_nu0 : nuStar < nu0 := by
        rcases eq_or_lt_of_le hnu0_mem.1 with heq | hlt
        · subst heq; dsimp only [g] at hnu0_eq; linarith
        · exact hlt
      have hnu0_lt_r : nu0 < r := by
        rcases eq_or_lt_of_le hnu0_mem.2 with heq | hlt
        · subst heq; dsimp only [g] at hnu0_eq; linarith
        · exact hlt
      have hFderiv_neg : ∀ x : ℝ, nuStar < x → abelesTransferDerivEq21 Vthr r c1 c2 x < 0 := by
        intro x hxs
        have hxpos : 0 < x := lt_trans hnuStar_pos hxs
        unfold abelesTransferDerivEq21; dsimp only
        have hmu_lt : c1 * x + Vthr < 0 := by
          have : Vthr < K1 * J * x := (div_lt_iff₀' (mul_pos hK1 hJ)).mp hxs
          simp only [c1]; linarith
        have hsq : 0 < Real.sqrt (c2 * x) := Real.sqrt_pos.mpr (mul_pos hc2 hxpos)
        have hsq8 : 0 < Real.sqrt (8 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (div_pos hr hxpos)
            (div_neg_of_neg_of_pos hmu_lt (mul_pos hsq8 hsq)))
          (Real.exp_pos _)
      have huniq : ∀ nu' : ℝ, nuStar < nu' → abelesTransfer Vthr r c1 c2 nu' = nu' → nu' = nu0 := by
        intro nu' hgt' heq'
        have hanti : StrictAntiOn g (Set.Ici nuStar) :=
          strictAntiOn_of_deriv_neg (convex_Ici nuStar)
            (hg_cont.mono (fun x hx => lt_of_lt_of_le hnuStar_pos hx))
            (fun x hx => by
              have hxs : nuStar < x := by simpa [interior_Ici] using hx
              have hdg : HasDerivAt g (abelesTransferDerivEq21 Vthr r c1 c2 x - 1) x :=
                (hasDerivAt_abelesTransfer Vthr r c1 c2 x hc2 (lt_trans hnuStar_pos hxs)).fun_sub
                  (hasDerivAt_id' x)
              rw [hdg.deriv]
              linarith [hFderiv_neg x hxs])
        have hgnu' : g nu' = 0 := by dsimp only [g]; linarith
        rcases lt_trichotomy nu' nu0 with hlt | heq | hgt
        · linarith [hanti (le_of_lt hgt') (le_of_lt hstar_lt_nu0) hlt]
        · exact heq
        · linarith [hanti (le_of_lt hstar_lt_nu0) (le_of_lt hgt') hgt]
      refine ⟨lam, nu0, hlam_pos, hlam_lt_star, hstar_lt_nu0, hnu0_lt_r,
        by dsimp only [g] at hlam_eq; linarith,
        by dsimp only [g] at hnu0_eq; linarith,
        hFderiv_neg nu0 hstar_lt_nu0, huniq⟩

/-! ## Theorem 3: Lognormal weight heterogeneity and Section 3.3 inline erratum -/

private lemma gaussian_mgf_integral (m s k : ℝ) (hs : 0 < s) :
    (1 / (Real.sqrt (2 * Real.pi) * s)) *
      ∫ z : ℝ, Real.exp (k * z) * Real.exp (-((z - m) ^ 2) / (2 * s ^ 2)) =
      Real.exp (k * m + k ^ 2 * s ^ 2 / 2) := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hfn : (fun z : ℝ => Real.exp (k * z) * Real.exp (-((z - m) ^ 2) / (2 * s ^ 2))) =
      fun z : ℝ =>
        Real.exp (k * m + k ^ 2 * s ^ 2 / 2) *
          Real.exp (-(1 / (2 * s ^ 2)) * (z - (m + k * s ^ 2)) ^ 2) := by
    funext z; rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hsne]; ring
  rw [hfn, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ => Real.exp (-(1 / (2 * s ^ 2)) * u ^ 2)) (m + k * s ^ 2),
      integral_gaussian (1 / (2 * s ^ 2))]
  have hsqrt : Real.sqrt (Real.pi / (1 / (2 * s ^ 2))) = Real.sqrt (2 * Real.pi) * s := by
    rw [show Real.pi / (1 / (2 * s ^ 2)) = (2 * Real.pi) * s ^ 2 by field_simp [hsne],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hs)]
  rw [hsqrt]
  have hne : Real.sqrt (2 * Real.pi) * s ≠ 0 :=
    mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) hsne
  field_simp [hne]

theorem solution_lognormal_weight_heterogeneity_and_sec33_erratum :
    StatementLognormalWeightHeterogeneityAndSec33Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m s hs
    constructor
    · unfold lognormalMean; simpa using gaussian_mgf_integral m s 1 hs
    · unfold lognormalSecondMoment
      convert gaussian_mgf_integral m s 2 hs using 2; ring
  · intro m s
    unfold lognormalMean lognormalSecondMoment
    have hprod : Real.exp (2 * (m + s ^ 2)) = (Real.exp (m + s ^ 2 / 2)) ^ 2 * Real.exp (s ^ 2) := by
      rw [pow_two (Real.exp (m + s ^ 2 / 2)), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine ⟨hprod, ?_, ?_⟩
    · rw [hprod]
      nlinarith [Real.one_le_exp (sq_nonneg s), sq_nonneg (Real.exp (m + s ^ 2 / 2))]
    · rw [hprod]
      have hpos : 0 < (Real.exp (m + s ^ 2 / 2)) ^ 2 := by positivity
      constructor
      · intro hlt hs0; rw [hs0] at hlt; simp at hlt
      · intro hsne
        nlinarith [Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hsne)]
  · intro J g cE cI alphaE alphaI nuE nuI sE sI hJ hg hcE hcI haE haI hnuE hnuI
    have hmeanE : lognormalMean (lognormalLocExact J sE) sE = J := by
      unfold lognormalMean lognormalLocExact
      rw [show Real.log J - sE ^ 2 / 2 + sE ^ 2 / 2 = Real.log J by ring, Real.exp_log hJ]
    have hmeanI : lognormalMean (lognormalLocExact (g * J) sI) sI = g * J := by
      unfold lognormalMean lognormalLocExact
      rw [show Real.log (g * J) - sI ^ 2 / 2 + sI ^ 2 / 2 = Real.log (g * J) by ring,
          Real.exp_log (mul_pos hg hJ)]
    have hsec : ∀ X s : ℝ, 0 < X →
        lognormalSecondMoment (lognormalLocExact X s) s = X ^ 2 * Real.exp (s ^ 2) := by
      intro X s hX; unfold lognormalSecondMoment lognormalLocExact
      rw [show 2 * (Real.log X - s ^ 2 / 2 + s ^ 2) = ((2 : ℕ) : ℝ) * Real.log X + s ^ 2 by
            norm_num; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log hX]
    refine ⟨hmeanE, hmeanI, ?_, ?_⟩
    · unfold hetLognormalVar
      rw [hsec J sE hJ, hsec (g * J) sI (mul_pos hg hJ)]; ring
    · intro hsE
      have hexp_gt : 1 < Real.exp (sE ^ 2) := Real.one_lt_exp_iff.mpr (sq_pos_of_pos hsE)
      unfold hetLognormalVar
      rw [hsec J 0 hJ, hsec (g * J) 0 (mul_pos hg hJ), hsec J sE hJ, hsec (g * J) sE (mul_pos hg hJ)]
      simp only [zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, mul_one]
      have h1 : 0 < cE * alphaE * J ^ 2 * nuE := by positivity
      have h2 : 0 < cI * alphaI * (g * J) ^ 2 * nuI := by positivity
      constructor <;> nlinarith
  · intro Vthr mu sig1 sig2 hlt hsig1 hsig12
    have hq1 : abelesQ Vthr mu sig1 = gaussTail ((Vthr - mu) / sig1) := by
      unfold abelesQ; rw [gaussTail_eq_half_one_sub_erf]; congr 3; ring
    have hq2 : abelesQ Vthr mu sig2 = gaussTail ((Vthr - mu) / sig2) := by
      unfold abelesQ; rw [gaussTail_eq_half_one_sub_erf]; congr 3; ring
    rw [hq1, hq2]
    exact gaussTail_strictAnti (div_lt_div_of_pos_left (by linarith) hsig1 hsig12)
  · intro J s hJ
    have hm : lognormalMean (lognormalLocPrintedSec33 J s) s = J * Real.exp (-(s ^ 2) / 2) := by
      unfold lognormalMean lognormalLocPrintedSec33
      rw [show Real.log J - s ^ 2 + s ^ 2 / 2 = Real.log J + -(s ^ 2) / 2 by ring,
          Real.exp_add, Real.exp_log hJ]
    have hs2 : lognormalSecondMoment (lognormalLocPrintedSec33 J s) s = J ^ 2 := by
      unfold lognormalSecondMoment lognormalLocPrintedSec33
      rw [show 2 * (Real.log J - s ^ 2 + s ^ 2) = ((2 : ℕ) : ℝ) * Real.log J by norm_num,
          Real.exp_nat_mul, Real.exp_log hJ]
    refine ⟨hm, hs2, ?_⟩
    intro hsne
    have hs2pos : 0 < s ^ 2 := sq_pos_of_ne_zero hsne
    constructor
    · rw [hm]; nlinarith [Real.exp_lt_one_iff.mpr (by linarith : -(s ^ 2) / 2 < 0)]
    · rw [hs2]; unfold lognormalSecondMoment lognormalLocExact
      rw [show 2 * (Real.log J - s ^ 2 / 2 + s ^ 2) = ((2 : ℕ) : ℝ) * Real.log J + s ^ 2 by
            norm_num; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log hJ]
      nlinarith [Real.one_lt_exp_iff.mpr hs2pos, sq_pos_of_pos hJ]

/-! ## Theorem 4: Stochastic escape lifetime and Eq. (29) sign/normalization erratum -/

theorem solution_stochastic_escape_lifetime_and_eq29_erratum :
    StatementStochasticEscapeLifetimeAndEq29Erratum := by
  have hEq29_equiv : ∀ lam nu0 sig : ℝ,
      escapeProbExact lam nu0 sig = gaussTail ((nu0 - lam) / sig) ∧
      escapeProbExact lam nu0 sig =
        (1 / 2 : ℝ) * (1 - errorFunc ((nu0 - lam) / (Real.sqrt 2 * sig))) := by
    intro lam nu0 sig
    have h1 : escapeProbExact lam nu0 sig =
        (1 / 2 : ℝ) * (1 - errorFunc ((nu0 - lam) / (Real.sqrt 2 * sig))) := by
      unfold escapeProbExact
      rw [show (lam - nu0) / (Real.sqrt 2 * sig) = -((nu0 - lam) / (Real.sqrt 2 * sig)) by ring,
          errorFunc_neg]
      ring
    refine ⟨?_, h1⟩
    rw [h1, gaussTail_eq_half_one_sub_erf]; congr 3; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam nu0 sig hsig
    have ⟨hgt, herf⟩ := hEq29_equiv lam nu0 sig
    exact ⟨by rw [integral_Iic_gaussian_shifted lam nu0 sig hsig, hgt], hgt, herf⟩
  · intro tau0 lam nu0 sig htau0 hlt hsig
    dsimp only
    set z := (nu0 - lam) / sig
    have hz : 0 < z := div_pos (by linarith) hsig
    have hgt := (hEq29_equiv lam nu0 sig).1
    have hp_pos : 0 < escapeProbExact lam nu0 sig := by rw [hgt]; exact gaussTail_pos z
    have hp_lt_half : escapeProbExact lam nu0 sig < 1 / 2 := by
      rw [hgt, ← gaussTail_zero]; exact gaussTail_strictAnti hz
    have hmills : escapeProbExact lam nu0 sig <
        (1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2) := by
      rw [hgt]; exact gaussTail_mills_lt hz
    refine ⟨hp_pos, hp_lt_half, ?_, ?_⟩
    · unfold escapeLifetime; rw [lt_div_iff₀ hp_pos]; nlinarith
    · unfold escapeLifetime; rw [lt_div_iff₀ hp_pos]
      have hfac : 0 < tau0 * Real.sqrt (2 * Real.pi) * z * Real.exp (z ^ 2 / 2) := by positivity
      calc tau0 * Real.sqrt (2 * Real.pi) * z * Real.exp (z ^ 2 / 2) * escapeProbExact lam nu0 sig
          < tau0 * Real.sqrt (2 * Real.pi) * z * Real.exp (z ^ 2 / 2) *
              ((1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2)) :=
            mul_lt_mul_of_pos_left hmills hfac
        _ = tau0 * (Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2) / 2)) := by
            have hne : Real.sqrt (2 * Real.pi) * z ≠ 0 := by positivity
            field_simp [hne]
        _ = tau0 := by
            rw [← Real.exp_add, show z ^ 2 / 2 + -(z ^ 2) / 2 = 0 by ring, Real.exp_zero, mul_one]
  · intro lam nu0 sig _
    unfold escapeProbPrintedEq29 escapeProbExact
    rw [show (lam - nu0) / (Real.sqrt 2 * sig) = -((nu0 - lam) / (Real.sqrt 2 * sig)) by ring,
        errorFunc_neg]
    constructor <;> ring
  · intro tau0 lam nu0 sig htau0 hlt hsig
    have hgt := (hEq29_equiv lam nu0 sig).1
    have hsum : escapeProbPrintedEq29 lam nu0 sig + escapeProbExact lam nu0 sig = 1 := by
      unfold escapeProbPrintedEq29 escapeProbExact; ring
    have hz : 0 < (nu0 - lam) / sig := div_pos (by linarith) hsig
    have hp_pos : 0 < escapeProbExact lam nu0 sig := by rw [hgt]; exact gaussTail_pos _
    have hp_lt_half : escapeProbExact lam nu0 sig < 1 / 2 := by
      rw [hgt, ← gaussTail_zero]; exact gaussTail_strictAnti hz
    have hpr_pos : 0 < escapeProbPrintedEq29 lam nu0 sig := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · unfold escapeLifetime; rw [lt_div_iff₀ hpr_pos]; nlinarith
    · unfold escapeLifetime; rw [div_lt_iff₀ hpr_pos]; nlinarith
  · intro tau0 lam1 lam2 nu0 sig htau0 h12 h2n hsig
    have hgt1 := (hEq29_equiv lam1 nu0 sig).1
    have hgt2 := (hEq29_equiv lam2 nu0 sig).1
    have hp_lt : escapeProbExact lam1 nu0 sig < escapeProbExact lam2 nu0 sig := by
      rw [hgt1, hgt2]; exact gaussTail_strictAnti (div_lt_div_of_pos_right (by linarith) hsig)
    have hp1_pos : 0 < escapeProbExact lam1 nu0 sig := by rw [hgt1]; exact gaussTail_pos _
    have hsum1 : escapeProbPrintedEq29 lam1 nu0 sig + escapeProbExact lam1 nu0 sig = 1 := by
      unfold escapeProbPrintedEq29 escapeProbExact; ring
    have hsum2 : escapeProbPrintedEq29 lam2 nu0 sig + escapeProbExact lam2 nu0 sig = 1 := by
      unfold escapeProbPrintedEq29 escapeProbExact; ring
    have hpr2_pos : 0 < escapeProbPrintedEq29 lam2 nu0 sig := by
      have : escapeProbExact lam2 nu0 sig < 1 := by rw [hgt2]; exact gaussTail_lt_one _
      linarith
    exact ⟨div_lt_div_of_pos_left htau0 hp1_pos hp_lt,
      div_lt_div_of_pos_left htau0 hpr2_pos (by linarith)⟩
  · have hgt := (hEq29_equiv 10 40 10).1
    constructor
    · have hmills : escapeProbExact 10 40 10 <
          (1 / (Real.sqrt (2 * Real.pi) * 3)) * Real.exp (-(9 / 2)) := by
        rw [hgt, show (40 - 10 : ℝ) / 10 = 3 by norm_num]
        simpa [show -((3 : ℝ) ^ 2) / 2 = -(9 / 2) by norm_num] using
          gaussTail_mills_lt (by norm_num : (0 : ℝ) < 3)
      have hp_pos : 0 < escapeProbExact 10 40 10 := by rw [hgt]; exact gaussTail_pos _
      have hsq2pi : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) :=
        calc (5 / 2 : ℝ) = Real.sqrt (25 / 4) := by norm_num
          _ < Real.sqrt (2 * Real.pi) :=
            Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
      have hexp_gt : (897 / 10 : ℝ) < Real.exp (9 / 2) := exp_nine_halves_gt
      have hlow : (10000 : ℝ) < 15 * Real.sqrt (2 * Real.pi) * 3 * Real.exp (9 / 2) := by
        have h1 : (45 * (5 / 2 : ℝ)) < 15 * Real.sqrt (2 * Real.pi) * 3 := by linarith
        nlinarith
      unfold escapeLifetime; rw [lt_div_iff₀ hp_pos]
      have hmul := mul_lt_mul_of_pos_left hmills
        (show 0 < 15 * Real.sqrt (2 * Real.pi) * 3 * Real.exp (9 / 2) by positivity)
      have hsimp :
          15 * Real.sqrt (2 * Real.pi) * 3 * Real.exp (9 / 2) *
              ((1 / (Real.sqrt (2 * Real.pi) * 3)) * Real.exp (-(9 / 2))) = 15 := by
        have hne : Real.sqrt (2 * Real.pi) * 3 ≠ 0 := by positivity
        calc 15 * Real.sqrt (2 * Real.pi) * 3 * Real.exp (9 / 2) *
                ((1 / (Real.sqrt (2 * Real.pi) * 3)) * Real.exp (-(9 / 2)))
            = 15 * (Real.exp (9 / 2) * Real.exp (-(9 / 2))) := by field_simp [hne]
          _ = 15 := by rw [← Real.exp_add]; norm_num
      rw [hsimp] at hmul; nlinarith
    · have hsum : escapeProbPrintedEq29 10 40 10 + escapeProbExact 10 40 10 = 1 := by
        unfold escapeProbPrintedEq29 escapeProbExact; ring
      have hp_lt_half : escapeProbExact 10 40 10 < 1 / 2 := by
        rw [hgt, ← gaussTail_zero]; exact gaussTail_strictAnti (by norm_num)
      unfold escapeLifetime; rw [div_lt_iff₀ (by linarith)]; linarith

/-! ## Theorem 5: Population rate Eq. (6), binomial moments Eq. (22)-(23), CV & correlations -/

private lemma binom_poly_sum (N : ℕ) (q x : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * x ^ k * (1 - q) ^ (N - k) =
      (x + (1 - q)) ^ N := by
  rw [add_pow]
  exact Finset.sum_congr rfl (fun k _ => by ring)

private lemma binom_deriv1_identity (N : ℕ) (q x : ℝ) :
    ∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * (1 - q) ^ (N - k) =
      (N : ℝ) * (x + (1 - q)) ^ (N - 1) := by
  have hd_lhs : HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * t ^ k * (1 - q) ^ (N - k))
      (∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * (1 - q) ^ (N - k)) x :=
    HasDerivAt.fun_sum (fun k _ =>
      ((hasDerivAt_pow k x).const_mul (Nat.choose N k : ℝ)).mul_const ((1 - q) ^ (N - k)))
  have hd_rhs : HasDerivAt (fun t : ℝ => (t + (1 - q)) ^ N)
      ((N : ℝ) * (x + (1 - q)) ^ (N - 1)) x :=
    ((hasDerivAt_pow N (x + (1 - q))).comp x ((hasDerivAt_id' x).add_const (1 - q))).congr_deriv
      (by ring)
  rw [funext (binom_poly_sum N q)] at hd_lhs
  exact hd_lhs.unique hd_rhs

private lemma binom_first_moment (N : ℕ) (q : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * binomPMF N k q = (N : ℝ) * q := by
  have heq := binom_deriv1_identity N q q
  rw [show q + (1 - q) = 1 by ring, one_pow, mul_one] at heq
  have hmul : q * (∑ k ∈ Finset.range (N + 1),
      (Nat.choose N k : ℝ) * ((k : ℝ) * q ^ (k - 1)) * (1 - q) ^ (N - k)) = q * (N : ℝ) := by
    rw [heq]
  rw [Finset.mul_sum] at hmul
  calc ∑ k ∈ Finset.range (N + 1), (k : ℝ) * binomPMF N k q
      = ∑ k ∈ Finset.range (N + 1),
          q * ((Nat.choose N k : ℝ) * ((k : ℝ) * q ^ (k - 1)) * (1 - q) ^ (N - k)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold binomPMF
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
    _ = (N : ℝ) * q := by linarith

private lemma binom_falling_second_moment (N : ℕ) (q : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((k : ℝ) - 1) * binomPMF N k q =
      (N : ℝ) * ((N : ℝ) - 1) * q ^ 2 := by
  have hd2_lhs : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * (1 - q) ^ (N - k))
      (∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℝ) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * q ^ (k - 1 - 1))) *
          (1 - q) ^ (N - k)) q :=
    HasDerivAt.fun_sum (fun k _ =>
      (((hasDerivAt_pow (k - 1) q).const_mul (k : ℝ)).const_mul (Nat.choose N k : ℝ)).mul_const
        ((1 - q) ^ (N - k)))
  have hd2_rhs : HasDerivAt (fun x : ℝ => (N : ℝ) * (x + (1 - q)) ^ (N - 1))
      ((N : ℝ) * (((N - 1 : ℕ) : ℝ) * (q + (1 - q)) ^ (N - 1 - 1))) q :=
    (((hasDerivAt_pow (N - 1) (q + (1 - q))).comp q
      ((hasDerivAt_id' q).add_const (1 - q))).const_mul (N : ℝ)).congr_deriv (by ring)
  rw [funext (binom_deriv1_identity N q)] at hd2_lhs
  have heq := hd2_lhs.unique hd2_rhs
  rw [show q + (1 - q) = 1 by ring, one_pow, mul_one] at heq
  have hNcast : (N : ℝ) * ((N - 1 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    cases N with
    | zero => simp
    | succ m => simp [Nat.cast_add]
  rw [hNcast] at heq
  have hmul : q ^ 2 * (∑ k ∈ Finset.range (N + 1),
      (Nat.choose N k : ℝ) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * q ^ (k - 1 - 1))) *
        (1 - q) ^ (N - k)) = q ^ 2 * ((N : ℝ) * ((N : ℝ) - 1)) := by rw [heq]
  rw [Finset.mul_sum] at hmul
  calc ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((k : ℝ) - 1) * binomPMF N k q
      = ∑ k ∈ Finset.range (N + 1),
          q ^ 2 * ((Nat.choose N k : ℝ) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * q ^ (k - 1 - 1))) *
            (1 - q) ^ (N - k)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold binomPMF
        cases k with
        | zero => simp
        | succ m =>
          cases m with
          | zero => simp
          | succ m' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
    _ = (N : ℝ) * ((N : ℝ) - 1) * q ^ 2 := by linarith

theorem solution_population_rate_count_variance_and_data_analysis_errata :
    StatementPopulationRateCountVarianceAndDataAnalysisErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N M dt chi hN hM hdt
    unfold popRatePrintedEq6 popRateExact
    rw [← Finset.sum_div]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    field_simp [hNne, hMne, hdt]
  · dsimp only; unfold popRateExact popRatePrintedEq6
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · intro N q
    have h0 : ∑ k ∈ Finset.range (N + 1), binomPMF N k q = 1 := by
      have h := binom_poly_sum N q q
      rw [show q + (1 - q) = 1 by ring, one_pow] at h; exact h
    have h1 := binom_first_moment N q
    have h2 := binom_falling_second_moment N q
    refine ⟨h0, h1, ?_⟩
    have hdecomp :
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - (N : ℝ) * q) ^ 2 * binomPMF N k q =
        (∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((k : ℝ) - 1) * binomPMF N k q) +
        (1 - 2 * (N : ℝ) * q) * (∑ k ∈ Finset.range (N + 1), (k : ℝ) * binomPMF N k q) +
        ((N : ℝ) * q) ^ 2 * (∑ k ∈ Finset.range (N + 1), binomPMF N k q) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hdecomp, h2, h1, h0]; ring
  · intro N q alpha hN hq0 hq1 halpha
    unfold countVarPrintedEq23 countVarScaled countVarCompoundPoisson countVarBernoulli
    have h1q : 0 < 1 - q := by linarith
    have hsc_ne : N * q * (1 - q) * alpha ^ 2 ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, by ring, ?_⟩
    · field_simp [hsc_ne, ne_of_gt halpha]
    · nlinarith [mul_pos (mul_pos hN hq0) halpha]
    · linarith [show 0 < N * q * alpha * ((1 - q) * alpha) by positivity]
    · intro hne
      constructor
      · intro heq
        have h1a : 1 - alpha = 0 := (mul_eq_zero.mp (by linarith :
          N * q * (1 - q) * alpha * (1 - alpha) = 0)).resolve_left (by positivity)
        exact hne (by linarith)
      · intro heq
        have ha1 : alpha - 1 = 0 := (mul_eq_zero.mp (by linarith :
          N * q ^ 2 * alpha * (alpha - 1) = 0)).resolve_left (by positivity)
        exact hne (by linarith)
  · unfold countVarScaled countVarPrintedEq23 countVarBernoulli countVarCompoundPoisson; norm_num
  · intro m x y hm
    dsimp only
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    set mx := (∑ t : Fin m, x t) / (m : ℝ)
    set mx2 := (∑ t : Fin m, (x t) ^ 2) / (m : ℝ)
    have hvar_eq : mx2 - mx ^ 2 = (∑ t : Fin m, (x t - mx) ^ 2) / (m : ℝ) := by
      have hsum_mx : ∑ t : Fin m, x t = (m : ℝ) * mx := by simp only [mx]; field_simp [hm_ne]
      have hexp : ∑ t : Fin m, (x t - mx) ^ 2 =
          (∑ t : Fin m, (x t) ^ 2) - 2 * mx * (∑ t : Fin m, x t) + (m : ℝ) * mx ^ 2 := by
        have h1 : ∀ t : Fin m, (x t - mx) ^ 2 = (x t) ^ 2 - 2 * mx * x t + mx ^ 2 := fun t => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, hsum_mx]; simp only [mx2]; field_simp [hm_ne]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hvar_eq]
      exact div_nonneg (Finset.sum_nonneg (fun t _ => sq_nonneg _)) (le_of_lt hm_pos)
    · rw [hvar_eq, div_eq_zero_iff]
      constructor
      · intro h
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (x t - mx))).mp
          (h.resolve_right hm_ne)
        intro t; have := sq_eq_zero_iff.mp (hterm0 t (Finset.mem_univ t)); linarith
      · intro hall; left
        exact Finset.sum_eq_zero (fun t _ => by rw [hall t, sub_self, zero_pow (by norm_num)])
    · intro hax hay
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) x y
      set ax := (∑ t : Fin m, (x t) ^ 2) / (m : ℝ)
      set ay := (∑ t : Fin m, (y t) ^ 2) / (m : ℝ)
      set cxy := (∑ t : Fin m, x t * y t) / (m : ℝ)
      have hsq_le : cxy ^ 2 ≤ ax * ay := by
        simp only [cxy, ax, ay]; rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
      have hden_pos : 0 < Real.sqrt (ax * ay) := Real.sqrt_pos.mpr (mul_pos hax hay)
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le

end BioProblems.SelfSustainedAIActivity
