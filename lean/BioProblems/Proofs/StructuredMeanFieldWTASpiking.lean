import BioProblems.Statements.StructuredMeanFieldWTASpiking

/-!
# Proofs for Structured Mean-field Variational Inference and Learning in Winner-take-all Spiking Neural Networks

Complete machine-checked Lean 4 proofs for Shashwat Shukla, Hideaki Shimazaki,
and Udayan Ganguly (2019), arXiv:1911.05943 (q-bio.NC).
-/

namespace BioProblems.StructuredMeanFieldWTASpiking

/-! ## Elementary exponential, logarithm, and improper-integral helpers -/

private lemma log_le_sub_one_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

private lemma log_lt_sub_one_of_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    Real.log x < x - 1 := by
  have hlog_ne : Real.log x ≠ 0 := by
    intro h0
    have := congrArg Real.exp h0
    rw [Real.exp_log hx, Real.exp_zero] at this
    exact hne this
  have h := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at h
  linarith

private lemma hasDerivAt_exp_neg_div (τ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s / τ)) (-(1 / τ) * Real.exp (-t / τ)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -s / τ) (-(1 / τ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (-1 / τ) * s) (-1 / τ) t := by
      simpa using (hasDerivAt_id' t).const_mul (-1 / τ)
    have hfn : (fun s : ℝ => (-1 / τ) * s) = (fun s : ℝ => -s / τ) := by
      funext s; ring
    rw [hfn] at h1
    exact h1.congr_deriv (by ring)
  have hcomp := (Real.hasDerivAt_exp (-t / τ)).comp t hlin
  exact hcomp.congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id)

private lemma integral_exp_neg_mul_Ioi_eq {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / a) * Real.exp (-a * t)) (Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * x)) x :=
      ((Real.hasDerivAt_exp (-a * x)).comp x
        ((hasDerivAt_id' x).const_mul (-a))).congr_deriv (by ring)
    have h2 := h1.const_mul (-(1 / a))
    have hane : a ≠ 0 := ne_of_gt ha
    exact h2.congr_deriv (by field_simp [hane])
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a * t))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have htend : Filter.Tendsto (fun t : ℝ => -(1 / a) * Real.exp (-a * t))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_atTop ha).const_mul (-(1 / a))
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hres
  exact hres

private lemma integral_exp_neg_div_Ioi_eq {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / τ) = τ := by
  have hfn : (fun t : ℝ => Real.exp (-t / τ)) = (fun t : ℝ => Real.exp (-(1 / τ) * t)) := by
    funext t; congr 1; ring
  rw [hfn, integral_exp_neg_mul_Ioi_eq (one_div_pos.mpr hτ)]
  field_simp [ne_of_gt hτ]

private lemma integrableOn_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t / τ))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have hfn : (fun t : ℝ => Real.exp (-t / τ)) = (fun t : ℝ => Real.exp (-(1 / τ) * t)) := by
    funext t; congr 1; ring
  rw [hfn]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hτ)) 0

private lemma unitDoubleExpKernel_symm (tf ts t : ℝ) :
    unitDoubleExpKernel tf ts t = unitDoubleExpKernel ts tf t := by
  unfold unitDoubleExpKernel doubleExpKernel
  by_cases h : tf = ts
  · subst h; ring
  · have h1 : tf - ts ≠ 0 := sub_ne_zero.mpr h
    have h2 : ts - tf ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2]
    ring

private lemma unitDoubleExpKernel_pos {tf ts t : ℝ}
    (htf : 0 < tf) (hts : 0 < ts) (hne : tf ≠ ts) (ht : 0 < t) :
    0 < unitDoubleExpKernel tf ts t := by
  unfold unitDoubleExpKernel doubleExpKernel
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : -t / tf < -t / ts := by
      have h1 : t / ts < t / tf := div_lt_div_of_pos_left ht htf hlt
      linarith [neg_div tf t, neg_div ts t]
    have hexp : Real.exp (-t / tf) - Real.exp (-t / ts) < 0 :=
      sub_neg.mpr (Real.exp_lt_exp.mpr hdiv)
    have hk : 1 / (tf - ts) < 0 := div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hlt)
    exact mul_pos_of_neg_of_neg hk hexp
  · have hdiv : -t / ts < -t / tf := by
      have h1 : t / tf < t / ts := div_lt_div_of_pos_left ht hts hgt
      linarith [neg_div tf t, neg_div ts t]
    have hexp : 0 < Real.exp (-t / tf) - Real.exp (-t / ts) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr hdiv)
    have hk : 0 < 1 / (tf - ts) := div_pos zero_lt_one (sub_pos.mpr hgt)
    exact mul_pos hk hexp

private lemma integral_unitDoubleExpKernel_Ioi {tf ts : ℝ}
    (htf : 0 < tf) (hts : 0 < ts) (hne : tf ≠ ts) :
    ∫ t in Set.Ioi (0 : ℝ), unitDoubleExpKernel tf ts t = 1 := by
  unfold unitDoubleExpKernel doubleExpKernel
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrableOn_exp_neg_div_Ioi htf) (integrableOn_exp_neg_div_Ioi hts),
    integral_exp_neg_div_Ioi_eq htf, integral_exp_neg_div_Ioi_eq hts]
  have hsub : tf - ts ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub]

private lemma integral_unitDoubleExpKernel_sq_Ioi {tf ts : ℝ}
    (htf : 0 < tf) (hts : 0 < ts) (hne : tf ≠ ts) :
    ∫ t in Set.Ioi (0 : ℝ), (unitDoubleExpKernel tf ts t) ^ 2 = 1 / (2 * (tf + ts)) := by
  have hsq : (fun t : ℝ => (unitDoubleExpKernel tf ts t) ^ 2) =
      fun t : ℝ => (1 / (tf - ts)) ^ 2 *
        ((Real.exp (-(2 / tf) * t) - 2 * Real.exp (-(1 / tf + 1 / ts) * t)) +
          Real.exp (-(2 / ts) * t)) := by
    funext t
    unfold unitDoubleExpKernel doubleExpKernel
    have he1 : (Real.exp (-t / tf)) ^ 2 = Real.exp (-(2 / tf) * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : (Real.exp (-t / ts)) ^ 2 = Real.exp (-(2 / ts) * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-t / tf) * Real.exp (-t / ts) = Real.exp (-(1 / tf + 1 / ts) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (1 / (tf - ts) * (Real.exp (-t / tf) - Real.exp (-t / ts))) ^ 2
          = (1 / (tf - ts)) ^ 2 *
              ((Real.exp (-t / tf)) ^ 2 - 2 * (Real.exp (-t / tf) * Real.exp (-t / ts)) +
                (Real.exp (-t / ts)) ^ 2) := by ring
      _ = _ := by rw [he1, he2, he3]
  rw [hsq, MeasureTheory.integral_const_mul]
  have ha1 : 0 < 2 / tf := div_pos (by norm_num) htf
  have ha2 : 0 < 1 / tf + 1 / ts := add_pos (one_div_pos.mpr htf) (one_div_pos.mpr hts)
  have ha3 : 0 < 2 / ts := div_pos (by norm_num) hts
  have hi1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 / tf) * t))
      (Set.Ioi 0) MeasureTheory.volume := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha1) 0
  have hi2 : MeasureTheory.IntegrableOn (fun t : ℝ => 2 * Real.exp (-(1 / tf + 1 / ts) * t))
      (Set.Ioi 0) MeasureTheory.volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha2) 0).const_mul 2
  have hi3 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 / ts) * t))
      (Set.Ioi 0) MeasureTheory.volume := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha3) 0
  have hi12 : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-(2 / tf) * t) - 2 * Real.exp (-(1 / tf + 1 / ts) * t))
      (Set.Ioi 0) MeasureTheory.volume := hi1.sub hi2
  rw [MeasureTheory.integral_add hi12 hi3,
    MeasureTheory.integral_sub hi1 hi2,
    MeasureTheory.integral_const_mul,
    integral_exp_neg_mul_Ioi_eq ha1,
    integral_exp_neg_mul_Ioi_eq ha2,
    integral_exp_neg_mul_Ioi_eq ha3]
  have hsub : tf - ts ≠ 0 := sub_ne_zero.mpr hne
  have htfne : tf ≠ 0 := ne_of_gt htf
  have htsne : ts ≠ 0 := ne_of_gt hts
  have hsumne : tf + ts ≠ 0 := ne_of_gt (add_pos htf hts)
  field_simp [hsub, htfne, htsne, hsumne]
  ring

/-! ## Helper lemmas for KL divergence and multi-child non-normalization -/

private lemma klDiv_nonneg_and_eq_zero {M : ℕ} {Q P : Fin M → ℝ}
    (hQpos : ∀ h, 0 < Q h) (hQsum : ∑ h : Fin M, Q h = 1)
    (hPpos : ∀ h, 0 < P h) (hPsum : ∑ h : Fin M, P h = 1) :
    0 ≤ klDiv Q P ∧ (klDiv Q P = 0 ↔ ∀ h : Fin M, Q h = P h) := by
  have hterm : ∀ h : Fin M, Q h - P h ≤ Q h * Real.log (Q h / P h) := by
    intro h
    have hdiv : 0 < P h / Q h := div_pos (hPpos h) (hQpos h)
    have hlog := log_le_sub_one_pos hdiv
    have hlog_inv : Real.log (Q h / P h) = -Real.log (P h / Q h) := by
      rw [Real.log_div (ne_of_gt (hQpos h)) (ne_of_gt (hPpos h)),
        Real.log_div (ne_of_gt (hPpos h)) (ne_of_gt (hQpos h))]
      ring
    rw [hlog_inv]
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hQpos h))
    have hqne : Q h ≠ 0 := ne_of_gt (hQpos h)
    have hrhs : Q h * (P h / Q h - 1) = P h - Q h := by field_simp [hqne]
    linarith
  have hge : 0 ≤ klDiv Q P := by
    unfold klDiv
    have hsum := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hterm h)
    rw [Finset.sum_sub_distrib, hQsum, hPsum, sub_self] at hsum
    exact hsum
  refine ⟨hge, ⟨?_, ?_⟩⟩
  · intro hzero h
    by_contra hne
    have hdiv : 0 < P h / Q h := div_pos (hPpos h) (hQpos h)
    have hdiv_ne : P h / Q h ≠ 1 := by
      intro h1
      have := (div_eq_one_iff_eq (ne_of_gt (hQpos h))).mp h1
      exact hne this.symm
    have hlt := log_lt_sub_one_of_ne_one hdiv hdiv_ne
    have hlog_inv : Real.log (Q h / P h) = -Real.log (P h / Q h) := by
      rw [Real.log_div (ne_of_gt (hQpos h)) (ne_of_gt (hPpos h)),
        Real.log_div (ne_of_gt (hPpos h)) (ne_of_gt (hQpos h))]
      ring
    have hstrict : Q h - P h < Q h * Real.log (Q h / P h) := by
      rw [hlog_inv]
      have hmul := mul_lt_mul_of_pos_left hlt (hQpos h)
      have hqne : Q h ≠ 0 := ne_of_gt (hQpos h)
      have hrhs : Q h * (P h / Q h - 1) = P h - Q h := by field_simp [hqne]
      linarith
    have hsum_lt : ∑ k : Fin M, (Q k - P k) < klDiv Q P := by
      unfold klDiv
      exact Finset.sum_lt_sum (fun k _ => hterm k) ⟨h, Finset.mem_univ h, hstrict⟩
    rw [Finset.sum_sub_distrib, hQsum, hPsum, sub_self] at hsum_lt
    linarith
  · intro heq
    unfold klDiv
    apply Finset.sum_eq_zero
    intro h _
    rw [heq h, div_self (ne_of_gt (hPpos h)), Real.log_one, mul_zero]

private lemma multi_child_prod_sum_lt_one {R K : ℕ} {q : Fin R → Fin K → ℝ}
    (hR : 2 ≤ R) (hK : 2 ≤ K) (hqpos : ∀ r i, 0 < q r i)
    (hqsum : ∀ r, ∑ i : Fin K, q r i = 1) :
    ∑ i : Fin K, ∏ r : Fin R, q r i < 1 := by
  have hq_lt_one : ∀ r i, q r i < 1 := by
    intro r i
    have hex : ∃ j : Fin K, j ≠ i := by
      by_cases h0 : (i : ℕ) = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro heq; have := congrArg Fin.val heq; simp at this; omega
    rcases hex with ⟨j, hji⟩
    have hsplit : ∑ k : Fin K, q r k = q r i + q r j +
        ∑ k ∈ (Finset.univ.erase i).erase j, q r k := by
      rw [← Finset.add_sum_erase Finset.univ (fun k => q r k) (Finset.mem_univ i)]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k => q r k) hjmem]
      ring
    have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, q r k :=
      Finset.sum_nonneg (fun k _ => le_of_lt (hqpos r k))
    linarith [hqsum r, hqpos r j]
  let r0 : Fin R := ⟨0, by omega⟩
  let r1 : Fin R := ⟨1, by omega⟩
  have hr10 : r1 ≠ r0 := by
    intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  have hterm : ∀ i : Fin K, ∏ r : Fin R, q r i < q r0 i := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun r => q r i) (Finset.mem_univ r0)]
    have hr1mem : r1 ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hr10, Finset.mem_univ r1⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase r0) (fun r => q r i) hr1mem]
    have hrest_le : ∏ r ∈ (Finset.univ.erase r0).erase r1, q r i ≤ 1 :=
      Finset.prod_le_one (fun r _ => le_of_lt (hqpos r i))
        (fun r _ => le_of_lt (hq_lt_one r i))
    have hprod_lt : q r1 i * ∏ r ∈ (Finset.univ.erase r0).erase r1, q r i < 1 := by
      have h1 : q r1 i * ∏ r ∈ (Finset.univ.erase r0).erase r1, q r i ≤ q r1 i * 1 :=
        mul_le_mul_of_nonneg_left hrest_le (le_of_lt (hqpos r1 i))
      linarith [hq_lt_one r1 i]
    calc
      q r0 i * (q r1 i * ∏ r ∈ (Finset.univ.erase r0).erase r1, q r i)
          < q r0 i * 1 := mul_lt_mul_of_pos_left hprod_lt (hqpos r0 i)
      _ = q r0 i := mul_one _
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hterm i)
  linarith [hqsum r0]

/-! ## Theorem 1: Variational Free Energy, Score-Function Gradients & Section 2 / Eqs. (11)-(12) Errata -/

theorem solution_free_energy_elbo_and_log_sum_erratum :
    StatementFreeEnergyELBOAndLogSumErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Eq. (1) decomposition & Gibbs inequality
    intro M Q Pjoint hM hQpos hQsum hPpos
    dsimp only
    set Px : ℝ := ∑ h : Fin M, Pjoint h
    set Ppost : Fin M → ℝ := fun h => Pjoint h / Px
    have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have hPx_pos : 0 < Px := Finset.sum_pos (fun h _ => hPpos h) hne
    have hPpost_pos : ∀ h, 0 < Ppost h := fun h => div_pos (hPpos h) hPx_pos
    have hPpost_sum : ∑ h : Fin M, Ppost h = 1 := by
      simp only [Ppost, ← Finset.sum_div]
      exact div_self (ne_of_gt hPx_pos)
    have hdecomp : freeEnergy Q Pjoint = -Real.log Px + klDiv Q Ppost := by
      unfold freeEnergy klDiv
      have hterm : ∀ h : Fin M,
          Q h * (Real.log (Q h) - Real.log (Pjoint h)) =
            Q h * (-Real.log Px) + Q h * Real.log (Q h / Ppost h) := by
        intro h
        have h1 : Real.log (Q h / Ppost h) =
            Real.log (Q h) - (Real.log (Pjoint h) - Real.log Px) := by
          rw [Real.log_div (ne_of_gt (hQpos h)) (ne_of_gt (hPpost_pos h)),
            Real.log_div (ne_of_gt (hPpos h)) (ne_of_gt hPx_pos)]
        rw [h1]; ring
      calc
        ∑ h : Fin M, Q h * (Real.log (Q h) - Real.log (Pjoint h))
            = ∑ h : Fin M, (Q h * (-Real.log Px) + Q h * Real.log (Q h / Ppost h)) :=
              Finset.sum_congr rfl (fun h _ => hterm h)
        _ = (∑ h : Fin M, Q h * (-Real.log Px)) + ∑ h : Fin M, Q h * Real.log (Q h / Ppost h) :=
              Finset.sum_add_distrib
        _ = (∑ h : Fin M, Q h) * (-Real.log Px) + ∑ h : Fin M, Q h * Real.log (Q h / Ppost h) := by
              rw [Finset.sum_mul]
        _ = -Real.log Px + ∑ h : Fin M, Q h * Real.log (Q h / Ppost h) := by
              rw [hQsum, one_mul]
    have ⟨hkl_nn, hkl_eq⟩ := klDiv_nonneg_and_eq_zero hQpos hQsum hPpost_pos hPpost_sum
    have hneg_err : freeEnergy Q Pjoint = -∑ h : Fin M, Q h * errorTerm Q Pjoint h := by
      unfold freeEnergy errorTerm
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro h _; ring
    refine ⟨hdecomp, hkl_nn, hkl_eq, by linarith, hneg_err, ?_⟩
    intro hPx_le
    have hlog_le : Real.log Px ≤ 0 := Real.log_nonpos (le_of_lt hPx_pos) hPx_le
    linarith
  · -- Part 2: Exact score-function zero-mean identity
    intro M Q Q' t₀ hQsum hQderiv hQne
    have hsum_deriv : HasDerivAt (fun t => ∑ h : Fin M, Q t h) (∑ h : Fin M, Q' t₀ h) t₀ :=
      HasDerivAt.fun_sum (fun h _ => hQderiv h)
    have hconst_eq : (fun t => ∑ h : Fin M, Q t h) = fun _ => (1 : ℝ) := funext hQsum
    rw [hconst_eq] at hsum_deriv
    have hzero : ∑ h : Fin M, Q' t₀ h = 0 := hsum_deriv.unique (hasDerivAt_const t₀ (1 : ℝ))
    calc
      ∑ h : Fin M, Q t₀ h * (Q' t₀ h / Q t₀ h)
          = ∑ h : Fin M, Q' t₀ h :=
            Finset.sum_congr rfl (fun h _ => mul_div_cancel₀ (Q' t₀ h) (hQne h))
      _ = 0 := hzero
  · -- Part 3: Eq. (2) gradient w.r.t. theta
    intro M Q P P' θ₀ hPpos hPderiv
    unfold freeEnergy
    have hterm : ∀ h : Fin M,
        HasDerivAt (fun θ => Q h * (Real.log (Q h) - Real.log (P θ h)))
          (Q h * (-(P' θ₀ h / P θ₀ h))) θ₀ := by
      intro h
      have hlog : HasDerivAt (fun θ => Real.log (P θ h)) (P' θ₀ h / P θ₀ h) θ₀ :=
        (hPderiv h).log (ne_of_gt (hPpos h))
      have hsub := (hasDerivAt_const θ₀ (Real.log (Q h))).fun_sub hlog
      have hmul := hsub.const_mul (Q h)
      exact hmul.congr_deriv (by ring)
    exact HasDerivAt.fun_sum (fun h _ => hterm h)
  · -- Part 4: Eq. (3) gradient w.r.t. phi
    intro M P Q Q' φ₀ hQsum hQpos hQderiv
    unfold freeEnergy
    have hsum_zero : ∑ h : Fin M, Q' φ₀ h = 0 := by
      have h1 : HasDerivAt (fun φ => ∑ h : Fin M, Q φ h) (∑ h : Fin M, Q' φ₀ h) φ₀ :=
        HasDerivAt.fun_sum (fun h _ => hQderiv h)
      have hconst : (fun φ => ∑ h : Fin M, Q φ h) = fun _ => (1 : ℝ) := funext hQsum
      rw [hconst] at h1
      exact h1.unique (hasDerivAt_const φ₀ (1 : ℝ))
    have hterm : ∀ h : Fin M,
        HasDerivAt (fun φ => Q φ h * (Real.log (Q φ h) - Real.log (P h)))
          (Q' φ₀ h * (Real.log (Q φ₀ h) - Real.log (P h)) + Q' φ₀ h) φ₀ := by
      intro h
      have hlog : HasDerivAt (fun φ => Real.log (Q φ h)) (Q' φ₀ h / Q φ₀ h) φ₀ :=
        (hQderiv h).log (ne_of_gt (hQpos h))
      have hsub := hlog.fun_sub (hasDerivAt_const φ₀ (Real.log (P h)))
      have hmul := (hQderiv h).fun_mul hsub
      have hqne : Q φ₀ h ≠ 0 := ne_of_gt (hQpos h)
      exact hmul.congr_deriv (by field_simp [hqne]; ring)
    have htot := HasDerivAt.fun_sum (u := Finset.univ) (fun h _ => hterm h)
    refine htot.congr_deriv ?_
    rw [Finset.sum_add_distrib, hsum_zero, add_zero]
    apply Finset.sum_congr rfl
    intro h _
    have hqne : Q φ₀ h ≠ 0 := ne_of_gt (hQpos h)
    field_simp [hqne]
    ring
  · -- Part 5: Erratum 1 (Sec. 2 inline surprise equation swaps log and sum)
    intro M Pjoint hM hPpos hPsum
    unfold surpriseExact surprisePrintedSec2
    set S : ℝ := ∑ h : Fin M, Pjoint h
    let h0 : Fin M := ⟨0, by omega⟩
    let h1 : Fin M := ⟨1, by omega⟩
    have h01 : h1 ≠ h0 := by
      intro heq; have := congrArg Fin.val heq; simp [h0, h1] at this
    have hSpos : 0 < S := Finset.sum_pos (fun h _ => hPpos h) ⟨h0, Finset.mem_univ h0⟩
    have hlt_S : ∀ h : Fin M, Pjoint h < S := by
      intro h
      have hex : ∃ k : Fin M, k ≠ h := by
        by_cases hh : h = h0
        · exact ⟨h1, by rw [hh]; exact h01⟩
        · exact ⟨h0, Ne.symm hh⟩
      rcases hex with ⟨k, hkh⟩
      have hsplit : S = Pjoint h + Pjoint k +
          ∑ j ∈ (Finset.univ.erase h).erase k, Pjoint j := by
        dsimp [S]
        rw [← Finset.add_sum_erase Finset.univ Pjoint (Finset.mem_univ h)]
        have hkmem : k ∈ Finset.univ.erase h := Finset.mem_erase.mpr ⟨hkh, Finset.mem_univ k⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase h) Pjoint hkmem]
        ring
      have hrest : 0 ≤ ∑ j ∈ (Finset.univ.erase h).erase k, Pjoint j :=
        Finset.sum_nonneg (fun j _ => le_of_lt (hPpos j))
      linarith [hPpos k]
    have hlog_neg : ∀ h : Fin M, Real.log (Pjoint h) < Real.log S := fun h =>
      Real.log_lt_log (hPpos h) (hlt_S h)
    have hlogS_le : Real.log S ≤ 0 := Real.log_nonpos (le_of_lt hSpos) hPsum
    have hsplit_log : ∑ h : Fin M, Real.log (Pjoint h) =
        Real.log (Pjoint h0) + Real.log (Pjoint h1) +
          ∑ j ∈ (Finset.univ.erase h0).erase h1, Real.log (Pjoint j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun h => Real.log (Pjoint h)) (Finset.mem_univ h0)]
      have h1mem : h1 ∈ Finset.univ.erase h0 := Finset.mem_erase.mpr ⟨h01, Finset.mem_univ h1⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase h0) (fun h => Real.log (Pjoint h)) h1mem]
      ring
    have hrest_le : ∑ j ∈ (Finset.univ.erase h0).erase h1, Real.log (Pjoint j) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => le_of_lt (lt_of_lt_of_le (hlog_neg j) hlogS_le))
    have hl0 : Real.log (Pjoint h0) < Real.log S := hlog_neg h0
    have hl1 : Real.log (Pjoint h1) < 0 := lt_of_lt_of_le (hlog_neg h1) hlogS_le
    linarith
  · -- Part 6: Concrete uniform witness for Erratum 1
    intro M hM
    dsimp only
    unfold surpriseExact surprisePrintedSec2
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    have hsum1 : ∑ _h : Fin M, (1 : ℝ) / (M : ℝ) = 1 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hMpos)]
    have hsumlog : -∑ _h : Fin M, Real.log ((1 : ℝ) / (M : ℝ)) = (M : ℝ) * Real.log (M : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine ⟨?_, hsumlog, ?_⟩
    · rw [hsum1, Real.log_one, neg_zero]
    · rw [hsumlog]
      exact mul_pos hMpos (Real.log_pos hMgt1)
  · -- Part 7: Erratum 2a (Eqs. (11)-(12) misplaced 1/Z inside prod_i => Z^{-K} and -K/Z != -1/Z)
    intro K θ i₀ hK hθpos
    dsimp only
    set Z : ℝ := ∑ k : Fin K, θ k
    set S : ℝ := ∑ k ∈ Finset.univ.erase i₀, θ k
    have hZeq : Z = θ i₀ + S :=
      (Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i₀)).symm
    have hSnn : 0 ≤ S := Finset.sum_nonneg (fun k _ => le_of_lt (hθpos k))
    have hZpos : 0 < Z := by linarith [hθpos i₀]
    have hfactor_general : ∀ t : ℝ,
        eq11FactorPrinted (fun i => if i = i₀ then t else θ i) i₀ = t / (t + S) ^ K := by
      intro t
      unfold eq11FactorPrinted
      have hsum_t : (∑ k : Fin K, if k = i₀ then t else θ k) = t + S := by
        rw [← Finset.add_sum_erase Finset.univ (fun k => if k = i₀ then t else θ k)
          (Finset.mem_univ i₀)]
        simp only [ite_true]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        simp [Finset.mem_erase.mp hk]
      rw [hsum_t, Finset.prod_mul_distrib]
      have hprod_const : ∏ _i : Fin K, (1 / (t + S)) = (1 / (t + S)) ^ K := by
        simp [Finset.prod_const, Finset.card_univ]
      have hprod_ite : (∏ i : Fin K, if i = i₀ then (if i = i₀ then t else θ i) else 1) = t := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [ite_true]
        have h1 : ∏ i ∈ Finset.univ.erase i₀,
            (if i = i₀ then (if i = i₀ then t else θ i) else 1) = 1 :=
          Finset.prod_eq_one (fun i hi => by simp [Finset.mem_erase.mp hi])
        rw [h1, mul_one]
      rw [hprod_const, hprod_ite, one_div_pow]
      ring
    have hfactor_θ : eq11FactorPrinted θ i₀ = θ i₀ / Z ^ K := by
      have heq_fn : (fun i : Fin K => if i = i₀ then θ i₀ else θ i) = θ := by
        funext i; by_cases h : i = i₀ <;> simp [h]
      have h := hfactor_general (θ i₀)
      rw [heq_fn, ← hZeq] at h
      exact h
    have hexact_general : ∀ t : ℝ,
        eq11FactorExact (fun i => if i = i₀ then t else θ i) i₀ = t / (t + S) := by
      intro t
      unfold eq11FactorExact
      simp only [ite_true]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun k => if k = i₀ then t else θ k)
        (Finset.mem_univ i₀)]
      simp only [ite_true]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      simp [Finset.mem_erase.mp hk]
    have hderiv_printed :
        HasDerivAt (fun t => Real.log (eq11FactorPrinted (fun i => if i = i₀ then t else θ i) i₀))
          (1 / θ i₀ - (K : ℝ) / Z) (θ i₀) := by
      have hlog_eq : (fun t => Real.log (eq11FactorPrinted (fun i => if i = i₀ then t else θ i) i₀))
          =ᶠ[nhds (θ i₀)] (fun t => Real.log t - (K : ℝ) * Real.log (t + S)) := by
        filter_upwards [eventually_gt_nhds (hθpos i₀)] with t ht
        have htS : 0 < t + S := by linarith
        rw [hfactor_general t,
          Real.log_div (ne_of_gt ht) (ne_of_gt (pow_pos htS K)),
          Real.log_pow]
      refine hlog_eq.hasDerivAt_iff.mpr ?_
      have hd1 : HasDerivAt Real.log (1 / θ i₀) (θ i₀) := by
        simpa [one_div] using Real.hasDerivAt_log (ne_of_gt (hθpos i₀))
      have hd2 : HasDerivAt (fun t => Real.log (t + S)) (1 / (θ i₀ + S)) (θ i₀) := by
        have hadd : HasDerivAt (fun t => t + S) 1 (θ i₀) :=
          (hasDerivAt_id' (θ i₀)).add_const S
        simpa [one_div] using hadd.log (ne_of_gt (by linarith : 0 < θ i₀ + S))
      have hsub := hd1.sub (hd2.const_mul (K : ℝ))
      rw [← hZeq] at hsub
      exact hsub.congr_deriv (by ring)
    have hderiv_exact :
        HasDerivAt (fun t => Real.log (eq11FactorExact (fun i => if i = i₀ then t else θ i) i₀))
          (1 / θ i₀ - 1 / Z) (θ i₀) := by
      have hlog_eq : (fun t => Real.log (eq11FactorExact (fun i => if i = i₀ then t else θ i) i₀))
          =ᶠ[nhds (θ i₀)] (fun t => Real.log t - Real.log (t + S)) := by
        filter_upwards [eventually_gt_nhds (hθpos i₀)] with t ht
        have htS : 0 < t + S := by linarith
        rw [hexact_general t, Real.log_div (ne_of_gt ht) (ne_of_gt htS)]
      refine hlog_eq.hasDerivAt_iff.mpr ?_
      have hd1 : HasDerivAt Real.log (1 / θ i₀) (θ i₀) := by
        simpa [one_div] using Real.hasDerivAt_log (ne_of_gt (hθpos i₀))
      have hd2 : HasDerivAt (fun t => Real.log (t + S)) (1 / (θ i₀ + S)) (θ i₀) := by
        have hadd : HasDerivAt (fun t => t + S) 1 (θ i₀) :=
          (hasDerivAt_id' (θ i₀)).add_const S
        simpa [one_div] using hadd.log (ne_of_gt (by linarith : 0 < θ i₀ + S))
      have hsub := hd1.sub hd2
      rw [← hZeq] at hsub
      exact hsub
    have hne_deriv : 1 / θ i₀ - (K : ℝ) / Z ≠ 1 / θ i₀ - 1 / Z := by
      intro heq
      have hKeq : (K : ℝ) / Z = 1 / Z := by linarith
      have hK1 : (K : ℝ) = 1 := (div_left_inj' (ne_of_gt hZpos)).mp hKeq
      have hKge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    exact ⟨hfactor_θ, hderiv_printed, hderiv_exact, hne_deriv⟩
  · -- Part 8: Erratum 2b (Eq. (5)/(12) multi-child non-normalization for R >= 2)
    intro R K q hR hK hqpos hqsum
    exact multi_child_prod_sum_lt_one hR hK hqpos hqsum
  · -- Part 9: Concrete uniform multi-child mass K^{1-R}
    intro R K hR hK
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hR1 : R = (R - 1) + 1 := by omega
    conv_lhs => rw [hR1, pow_succ]
    field_simp [hKne]

/-! ## Theorem 2: Hard-WTA Softmax, Logarithmic Dendrites, Exact Gibbs Sampling & Markov Blanket -/

theorem solution_hard_wta_gibbs_and_markov_blanket :
    StatementHardWTAGibbsAndMarkovBlanket := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Eq. (6) softmax positivity and unit total firing rate
    intro K u hK
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hden_pos : 0 < ∑ k : Fin K, Real.exp (u k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos (u k)) hne
    refine ⟨fun i => div_pos (Real.exp_pos (u i)) hden_pos, ?_⟩
    unfold softmaxWTA
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hden_pos)
  · -- Part 2: Eqs. (15)-(17) logarithmic-dendrite exact collapse
    intro R K φ state _hK hφpos
    dsimp only
    set I : Fin (R + 1) → Fin K → ℝ := fun r j => if j = state r then 1 else 0
    have hdend : ∀ r i, dendriteLogOut (I r) (φ r i) = Real.log (φ r i (state r)) := by
      intro r i
      unfold dendriteLogOut
      congr 1
      simp [I]
    have hexp : ∀ i, Real.exp (somaPotential I φ i) = ∏ r : Fin (R + 1), φ r i (state r) := by
      intro i
      unfold somaPotential
      simp_rw [hdend]
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro r _
      exact Real.exp_log (hφpos r i (state r))
    refine ⟨hdend, hexp, fun i => ?_⟩
    unfold softmaxWTA
    simp_rw [hexp]
  · -- Part 3: Eqs. (17)-(18) exact Gibbs full conditional & co-parent cancellation
    intro R S K Cext sib par ch _hK hCpos hsib hpar hch
    dsimp only
    set Qfull : Fin K → ℝ := fun i => Cext * (∏ s : Fin S, sib s) * par i * (∏ r : Fin R, ch r i)
    set u : Fin K → ℝ := fun i => Real.log (par i) + ∑ r : Fin R, Real.log (ch r i)
    set C : ℝ := Cext * ∏ s : Fin S, sib s
    have hC_pos : 0 < C := mul_pos hCpos (Finset.prod_pos (fun s _ => hsib s))
    have hC_ne : C ≠ 0 := ne_of_gt hC_pos
    have hQeq : ∀ k : Fin K, Qfull k = C * (par k * ∏ r : Fin R, ch r k) := by
      intro k; simp only [Qfull, C]; ring
    have hexp_u : ∀ k : Fin K, Real.exp (u k) = par k * ∏ r : Fin R, ch r k := by
      intro k
      simp only [u, Real.exp_add, Real.exp_log (hpar k), Real.exp_sum]
      congr 1
      apply Finset.prod_congr rfl
      intro r _
      exact Real.exp_log (hch r k)
    intro i
    have hratio : Qfull i / (∑ k : Fin K, Qfull k) =
        (par i * ∏ r : Fin R, ch r i) / (∑ k : Fin K, par k * ∏ r : Fin R, ch r k) := by
      simp_rw [hQeq]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ hC_ne]
    refine ⟨hratio, ?_⟩
    rw [hratio]
    unfold softmaxWTA
    simp_rw [hexp_u]
  · -- Part 4: Synaptic complexity reduction R * K < K ^ R for K >= 3, R >= 2
    refine ⟨?_, by norm_num⟩
    intro K R hK hR
    induction R, hR using Nat.le_induction with
    | base => nlinarith
    | succ r hr ih =>
      have hK_le_pow : K ≤ K ^ r := by
        have h1 : K ^ 1 ≤ K ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using h1
      have hstep1 : (r + 1) * K = r * K + K := by ring
      have hstep2 : K ^ (r + 1) = K ^ r * K := by rw [pow_succ]
      nlinarith

/-! ## Theorem 3: Hard-WTA Learning, Robbins-Monro Eq. (21), STDP Eq. (32) & Mirroring Eq. (36) -/

theorem solution_hard_wta_learning_robbins_monro_stdp_and_weight_mirroring :
    StatementHardWTALearningRobbinsMonroSTDPAndWeightMirroring := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Eqs. (28)-(31) normalization invariance, simplex & stationary-point preservation
    intro K θ φ i₀ δpre e hθsum hφsum
    have hsum_θ : ∑ i : Fin K, rescaledThetaUpdate θ i₀ δpre i = 0 := by
      unfold rescaledThetaUpdate
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      simp [hθsum]
    have hsum_φ : ∑ i : Fin K, rescaledPhiUpdate e φ i₀ δpre i = 0 := by
      unfold rescaledPhiUpdate
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      simp [hφsum]
    refine ⟨hsum_θ, hsum_φ, ?_, ?_⟩
    · intro hθnn hδ ξ hξ0 hξ1
      refine ⟨fun i => ?_, ?_⟩
      · unfold rescaledThetaUpdate
        rcases hδ with rfl | rfl
        · linarith [hθnn i]
        · have hite : (0 : ℝ) ≤ if i = i₀ then 1 else 0 := by split_ifs <;> norm_num
          have h1 : (0 : ℝ) ≤ (1 - ξ) * θ i := mul_nonneg (by linarith) (hθnn i)
          have h2 : (0 : ℝ) ≤ ξ * (if i = i₀ then 1 else 0) := mul_nonneg hξ0 hite
          linarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hθsum, hsum_θ, mul_zero, add_zero]
    · intro hθpos i
      dsimp only
      set raw : ℝ := (if i = i₀ then 1 else 0) * δpre / θ i - δpre
      have hrel : rescaledThetaUpdate θ i₀ δpre i = θ i * raw := by
        unfold rescaledThetaUpdate
        dsimp [raw]
        field_simp [ne_of_gt (hθpos i)]
      rw [hrel]
      refine ⟨?_, ?_⟩
      · exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (ne_of_gt (hθpos i)),
          fun h => by rw [h, mul_zero]⟩
      · calc
          0 ≤ θ i * raw ^ 2 := mul_nonneg (le_of_lt (hθpos i)) (sq_nonneg raw)
          _ = θ i * raw * raw := by ring
  · -- Part 2: Erratum 3 — Eq. (21) Robbins-Monro step-size audit
    have htend_inv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa [one_div] using h1
    have hnot_harm : ¬ Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
      intro hsum
      have hshift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        refine hsum.congr (fun n => by push_cast; rfl)
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hshift)
    have hbasel : HasSum (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) (Real.pi ^ 2 / 6) := by
      have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr
        hasSum_zeta_two
      simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, sub_zero] at h1
      refine h1.congr_fun (fun n => ?_)
      push_cast
      rw [div_pow, one_pow]
    have htend_sqrt : Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have hsqrt_top : Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1))
          Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      exact (tendsto_inv_atTop_zero.comp hsqrt_top).congr (fun n => by simp [one_div])
    have hnot_sqrt_sq : ¬ Summable (fun n : ℕ => (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2) := by
      have heq : (fun n : ℕ => (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2) =
          (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
        funext n
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      rw [heq]
      exact hnot_harm
    have hnot_sqrt : ¬ Summable (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)) := by
      intro hsum
      apply hnot_harm
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
        have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          nlinarith
        nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hle
    exact ⟨htend_inv, hnot_harm, hbasel, hbasel.summable, htend_sqrt, hnot_sqrt, hnot_sqrt_sq⟩
  · -- Part 3: Erratum 4 — Eq. (32) constant STDP window missing t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w0 ta tb t
      unfold stdpKernelPrintedEq32
      exact ⟨hasDerivAt_const t _, rfl⟩
    · intro w0 ta tb T
      unfold stdpKernelPrintedEq32
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    · intro w0 ta tb hw0 hta htb hne
      unfold stdpKernelPrintedEq32
      apply mul_ne_zero hw0
      intro hzero
      have hexp : Real.exp (-1 / ta) = Real.exp (-1 / tb) := sub_eq_zero.mp hzero
      have hdiv : -1 / ta = -1 / tb := Real.exp_injective hexp
      have : ta = tb := by
        have h1 : 1 / ta = 1 / tb := by linarith [neg_div ta (1 : ℝ), neg_div tb (1 : ℝ)]
        have h2 := congrArg (fun x => x⁻¹) h1
        simpa [one_div] using h2
      exact hne this
    · intro ta tb hta htb hne
      exact ⟨fun t ht => unitDoubleExpKernel_pos hta htb hne ht,
        integral_unitDoubleExpKernel_Ioi hta htb hne⟩
  · -- Part 4: Erratum 5 — Section 3.3 Eq. (35)-(36) bidirectional weight-mirroring stability audit
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e Nr lam δc φf φb
      unfold weightMirrorUpdate; ring
    · intro e Nr lam d hd
      rw [abs_mul]
      have hdpos : 0 < |d| := abs_pos.mpr hd
      have hiff : |d| * |1 - (e / Nr + lam)| < |d| ↔ |1 - (e / Nr + lam)| < 1 := by
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      rw [hiff, abs_lt]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    · intro lam d hlam hd
      rw [abs_mul]
      have hdpos : 0 < |d| := abs_pos.mpr hd
      have hlt : 1 < |1 - ((1 : ℝ) / 1 + lam)| := by
        rw [abs_of_neg (by linarith : 1 - ((1 : ℝ) / 1 + lam) < 0)]
        linarith
      nlinarith
    · intro Nr lam hNr
      constructor
      · intro h
        have hneg := (h (-1) (by norm_num) (by norm_num)).1
        have hpos := (h 1 (by norm_num) (by norm_num)).2
        have h1 : (-1 : ℝ) / Nr = -(1 / Nr) := by ring
        exact ⟨by linarith, by linarith⟩
      · intro ⟨hlo, hhi⟩ e he1 he2
        have hmin : (-1 : ℝ) / Nr ≤ e / Nr := div_le_div_of_nonneg_right he1 (le_of_lt hNr)
        have hmax : e / Nr ≤ 1 / Nr := div_le_div_of_nonneg_right he2 (le_of_lt hNr)
        have h1 : (-1 : ℝ) / Nr = -(1 / Nr) := by ring
        constructor <;> linarith
    · intro Nr hNr
      constructor
      · intro ⟨lam, h1, h2⟩
        have hlt : 1 / Nr < 1 := by linarith
        exact (div_lt_one hNr).mp hlt
      · intro hNr1
        refine ⟨1, ?_, ?_⟩
        · exact (div_lt_one hNr).mpr hNr1
        · have : 1 / Nr < 1 := (div_lt_one hNr).mpr hNr1
          linarith
    · intro K e Nr lam φ i₀ hφsum
      unfold weightMirrorUpdate
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [hφsum]

/-! ## Theorem 4: Soft-WTA Rate-Coding Kernel, Campbell Variance & Feedforward BP -/

private lemma unitDoubleExpKernel_peak_of_lt {tf ts : ℝ} (htf : 0 < tf) (hlt : tf < ts) :
    let tStar := (tf * ts / (ts - tf)) * Real.log (ts / tf)
    0 < tStar ∧
    HasDerivAt (unitDoubleExpKernel tf ts) 0 tStar ∧
    unitDoubleExpKernel tf ts tStar = (1 / ts) * Real.exp (-tStar / ts) ∧
    (∀ t : ℝ, 0 ≤ t → unitDoubleExpKernel tf ts t ≤ unitDoubleExpKernel tf ts tStar) := by
  dsimp only
  set tStar : ℝ := (tf * ts / (ts - tf)) * Real.log (ts / tf)
  have hts : 0 < ts := lt_trans htf hlt
  have hdiff_pos : 0 < ts - tf := sub_pos.mpr hlt
  have hratio_gt1 : 1 < ts / tf := (one_lt_div htf).mpr hlt
  have htStar_pos : 0 < tStar :=
    mul_pos (div_pos (mul_pos htf hts) hdiff_pos) (Real.log_pos hratio_gt1)
  have hderiv_all : ∀ t : ℝ,
      HasDerivAt (unitDoubleExpKernel tf ts)
        ((1 / (tf - ts)) * (-(1 / tf) * Real.exp (-t / tf) - -(1 / ts) * Real.exp (-t / ts))) t := by
    intro t
    unfold unitDoubleExpKernel doubleExpKernel
    exact ((hasDerivAt_exp_neg_div tf t).sub (hasDerivAt_exp_neg_div ts t)).const_mul (1 / (tf - ts))
  have hexp_rel : Real.exp (-tStar / tf) = (tf / ts) * Real.exp (-tStar / ts) := by
    have hsub : -tStar / tf - (-tStar / ts) = -Real.log (ts / tf) := by
      dsimp [tStar]
      field_simp [ne_of_gt htf, ne_of_gt hts, ne_of_gt hdiff_pos]
      ring
    have h1 : Real.exp (-tStar / tf) / Real.exp (-tStar / ts) = tf / ts := by
      rw [← Real.exp_sub, hsub, Real.exp_neg, Real.exp_log (div_pos hts htf), inv_div]
    rw [← h1]
    field_simp [ne_of_gt (Real.exp_pos (-tStar / ts))]
  have hderiv_zero : HasDerivAt (unitDoubleExpKernel tf ts) 0 tStar := by
    refine (hderiv_all tStar).congr_deriv ?_
    rw [hexp_rel]
    field_simp [ne_of_gt htf, ne_of_gt hts, ne_of_gt hdiff_pos]
    ring
  have hpeak_val : unitDoubleExpKernel tf ts tStar = (1 / ts) * Real.exp (-tStar / ts) := by
    unfold unitDoubleExpKernel doubleExpKernel
    rw [hexp_rel]
    have hne : tf - ts ≠ 0 := ne_of_lt (sub_neg.mpr hlt)
    field_simp [hne, ne_of_gt hts]
  have hderiv_sign : ∀ t : ℝ,
      (1 / (tf - ts)) * (-(1 / tf) * Real.exp (-t / tf) - -(1 / ts) * Real.exp (-t / ts)) =
        (1 / (ts - tf)) * (1 / ts) * Real.exp (-t / ts) *
          ((ts / tf) * Real.exp (-t * ((ts - tf) / (tf * ts))) - 1) := by
    intro t
    have hmul_exp : Real.exp (-t / ts) * Real.exp (-t * ((ts - tf) / (tf * ts))) =
        Real.exp (-t / tf) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt htf, ne_of_gt hts]
      ring
    have hne1 : tf - ts ≠ 0 := ne_of_lt (sub_neg.mpr hlt)
    have hne2 : ts - tf ≠ 0 := ne_of_gt hdiff_pos
    calc
      (1 / (tf - ts)) * (-(1 / tf) * Real.exp (-t / tf) - -(1 / ts) * Real.exp (-t / ts))
          = (1 / (ts - tf)) * ((1 / tf) * Real.exp (-t / tf) - (1 / ts) * Real.exp (-t / ts)) := by
            field_simp [hne1, hne2, ne_of_gt htf, ne_of_gt hts]; ring
      _ = (1 / (ts - tf)) * ((1 / tf) * (Real.exp (-t / ts) *
            Real.exp (-t * ((ts - tf) / (tf * ts)))) - (1 / ts) * Real.exp (-t / ts)) := by
            rw [hmul_exp]
      _ = (1 / (ts - tf)) * (1 / ts) * Real.exp (-t / ts) *
            ((ts / tf) * Real.exp (-t * ((ts - tf) / (tf * ts))) - 1) := by
            field_simp [ne_of_gt htf, ne_of_gt hts, hne2]
  have hmono_left : MonotoneOn (unitDoubleExpKernel tf ts) (Set.Icc 0 tStar) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar)
    · exact fun t _ => (hderiv_all t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv_all t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv_all t).deriv, hderiv_sign t]
      have hfactor_pos : 0 < (1 / (ts - tf)) * (1 / ts) * Real.exp (-t / ts) :=
        mul_pos (mul_pos (one_div_pos.mpr hdiff_pos) (one_div_pos.mpr hts)) (Real.exp_pos _)
      have hrate_pos : 0 < (ts - tf) / (tf * ts) := div_pos hdiff_pos (mul_pos htf hts)
      have harg : -Real.log (ts / tf) ≤ -t * ((ts - tf) / (tf * ts)) := by
        have h1 : t * ((ts - tf) / (tf * ts)) ≤ tStar * ((ts - tf) / (tf * ts)) :=
          mul_le_mul_of_nonneg_right (le_of_lt ht.2) (le_of_lt hrate_pos)
        have h2 : tStar * ((ts - tf) / (tf * ts)) = Real.log (ts / tf) := by
          dsimp [tStar]
          field_simp [ne_of_gt htf, ne_of_gt hts, ne_of_gt hdiff_pos]
        linarith
      have hexp_ge : tf / ts ≤ Real.exp (-t * ((ts - tf) / (tf * ts))) := by
        have h1 := Real.exp_le_exp.mpr harg
        rw [Real.exp_neg, Real.exp_log (div_pos hts htf), inv_div] at h1
        exact h1
      have hbr_nn : 0 ≤ (ts / tf) * Real.exp (-t * ((ts - tf) / (tf * ts))) - 1 := by
        have h1 := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt (div_pos hts htf))
        have h2 : (ts / tf) * (tf / ts) = 1 := by field_simp [ne_of_gt htf, ne_of_gt hts]
        linarith
      exact mul_nonneg (le_of_lt hfactor_pos) hbr_nn
  have hanti_right : AntitoneOn (unitDoubleExpKernel tf ts) (Set.Ici tStar) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici tStar)
    · exact fun t _ => (hderiv_all t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv_all t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv_all t).deriv, hderiv_sign t]
      have hfactor_pos : 0 < (1 / (ts - tf)) * (1 / ts) * Real.exp (-t / ts) :=
        mul_pos (mul_pos (one_div_pos.mpr hdiff_pos) (one_div_pos.mpr hts)) (Real.exp_pos _)
      have hrate_pos : 0 < (ts - tf) / (tf * ts) := div_pos hdiff_pos (mul_pos htf hts)
      have harg : -t * ((ts - tf) / (tf * ts)) ≤ -Real.log (ts / tf) := by
        have h1 : tStar * ((ts - tf) / (tf * ts)) ≤ t * ((ts - tf) / (tf * ts)) :=
          mul_le_mul_of_nonneg_right (le_of_lt ht) (le_of_lt hrate_pos)
        have h2 : tStar * ((ts - tf) / (tf * ts)) = Real.log (ts / tf) := by
          dsimp [tStar]
          field_simp [ne_of_gt htf, ne_of_gt hts, ne_of_gt hdiff_pos]
        linarith
      have hexp_le : Real.exp (-t * ((ts - tf) / (tf * ts))) ≤ tf / ts := by
        have h1 := Real.exp_le_exp.mpr harg
        rw [Real.exp_neg, Real.exp_log (div_pos hts htf), inv_div] at h1
        exact h1
      have hbr_np : (ts / tf) * Real.exp (-t * ((ts - tf) / (tf * ts))) - 1 ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_left hexp_le (le_of_lt (div_pos hts htf))
        have h2 : (ts / tf) * (tf / ts) = 1 := by field_simp [ne_of_gt htf, ne_of_gt hts]
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfactor_pos) hbr_np
  refine ⟨htStar_pos, hderiv_zero, hpeak_val, fun t ht => ?_⟩
  rcases le_total t tStar with hle | hge
  · exact hmono_left ⟨ht, hle⟩ ⟨le_of_lt htStar_pos, le_refl tStar⟩ hle
  · exact hanti_right (le_refl tStar) hge hge

theorem solution_soft_wta_belief_propagation_and_rate_coding_variance :
    StatementSoftWTABeliefPropagationAndRateCodingVariance := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Double-exponential kernel positivity, peak, exact moments & finite-time transient
    intro tf ts htf hts hne
    dsimp only
    set tStar : ℝ := (tf * ts / (ts - tf)) * Real.log (ts / tf)
    have hzero : unitDoubleExpKernel tf ts 0 = 0 := by
      unfold unitDoubleExpKernel doubleExpKernel; norm_num
    have hpeak : 0 < tStar ∧
        HasDerivAt (unitDoubleExpKernel tf ts) 0 tStar ∧
        unitDoubleExpKernel tf ts tStar = (1 / ts) * Real.exp (-tStar / ts) ∧
        (∀ t : ℝ, 0 ≤ t → unitDoubleExpKernel tf ts t ≤ unitDoubleExpKernel tf ts tStar) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact unitDoubleExpKernel_peak_of_lt htf hlt
      · have hsym := unitDoubleExpKernel_peak_of_lt hts hgt
        have htStar_sym : (ts * tf / (tf - ts)) * Real.log (tf / ts) = tStar := by
          dsimp [tStar]
          rw [Real.log_div (ne_of_gt htf) (ne_of_gt hts),
            Real.log_div (ne_of_gt hts) (ne_of_gt htf)]
          have h1 : tf - ts ≠ 0 := ne_of_gt (sub_pos.mpr hgt)
          have h2 : ts - tf ≠ 0 := ne_of_lt (sub_neg.mpr hgt)
          field_simp [h1, h2]; ring
        have hfn_sym : unitDoubleExpKernel ts tf = unitDoubleExpKernel tf ts :=
          funext (fun t => unitDoubleExpKernel_symm ts tf t)
        rw [htStar_sym, hfn_sym] at hsym
        rcases hsym with ⟨hpos, hderiv, hval_tf, hmax⟩
        have hval_ts : unitDoubleExpKernel tf ts tStar = (1 / ts) * Real.exp (-tStar / ts) := by
          have hsub : -tStar / tf - (-tStar / ts) = -Real.log (ts / tf) := by
            dsimp [tStar]
            field_simp [ne_of_gt htf, ne_of_gt hts, sub_ne_zero.mpr (Ne.symm hne)]
            ring
          have h1 : Real.exp (-tStar / tf) / Real.exp (-tStar / ts) = tf / ts := by
            rw [← Real.exp_sub, hsub, Real.exp_neg, Real.exp_log (div_pos hts htf), inv_div]
          rw [hval_tf]
          have h2 : Real.exp (-tStar / tf) = (tf / ts) * Real.exp (-tStar / ts) := by
            rw [← h1]; field_simp [ne_of_gt (Real.exp_pos (-tStar / ts))]
          rw [h2]; field_simp [ne_of_gt htf, ne_of_gt hts]
        exact ⟨hpos, hderiv, hval_ts, hmax⟩
    have hfinite : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, unitDoubleExpKernel tf ts t =
        1 - (ts * Real.exp (-T / ts) - tf * Real.exp (-T / tf)) / (ts - tf) := by
      intro T
      let F : ℝ → ℝ := fun t => (1 / (tf - ts)) *
        (-tf * Real.exp (-t / tf) + ts * Real.exp (-t / ts))
      have hderivF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt F (unitDoubleExpKernel tf ts t) t := by
        intro t _
        unfold unitDoubleExpKernel doubleExpKernel
        have hd1 := (hasDerivAt_exp_neg_div tf t).const_mul (-tf)
        have hd2 := (hasDerivAt_exp_neg_div ts t).const_mul ts
        have hd := (hd1.add hd2).const_mul (1 / (tf - ts))
        exact hd.congr_deriv (by field_simp [ne_of_gt htf, ne_of_gt hts]; ring)
      have hcont : Continuous (unitDoubleExpKernel tf ts) := by
        unfold unitDoubleExpKernel doubleExpKernel
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF
        (hcont.intervalIntegrable 0 T)]
      dsimp [F]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      have h1 : tf - ts ≠ 0 := sub_ne_zero.mpr hne
      have h2 : ts - tf ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      field_simp [h1, h2]
      ring
    exact ⟨hzero, fun t ht => unitDoubleExpKernel_pos htf hts hne ht,
      hpeak.1, hpeak.2.1, hpeak.2.2.1, hpeak.2.2.2,
      integral_unitDoubleExpKernel_Ioi htf hts hne,
      integral_unitDoubleExpKernel_sq_Ioi htf hts hne, hfinite⟩
  · -- Part 2: Campbell rate-coding mean invariance & 1/lambda_0 variance scaling
    intro tf ts rho lam0 htf hts hne hrho hlam0
    have hmean : ∫ s in Set.Ioi (0 : ℝ), (unitDoubleExpKernel tf ts s / lam0) * (lam0 * rho) = rho := by
      have hfn : (fun s : ℝ => (unitDoubleExpKernel tf ts s / lam0) * (lam0 * rho)) =
          fun s : ℝ => rho * unitDoubleExpKernel tf ts s := by
        funext s; field_simp [ne_of_gt hlam0]
      rw [hfn, MeasureTheory.integral_const_mul, integral_unitDoubleExpKernel_Ioi htf hts hne, mul_one]
    have hvar : (lam0 * rho) * ∫ s in Set.Ioi (0 : ℝ), (unitDoubleExpKernel tf ts s / lam0) ^ 2 =
        rho / (2 * lam0 * (tf + ts)) := by
      have hfn : (fun s : ℝ => (unitDoubleExpKernel tf ts s / lam0) ^ 2) =
          fun s : ℝ => (1 / lam0 ^ 2) * (unitDoubleExpKernel tf ts s) ^ 2 := by
        funext s; ring
      rw [hfn, MeasureTheory.integral_const_mul, integral_unitDoubleExpKernel_sq_Ioi htf hts hne]
      have hsum : tf + ts ≠ 0 := ne_of_gt (add_pos htf hts)
      field_simp [ne_of_gt hlam0, hsum]
    have htend : Filter.Tendsto (fun L : ℝ => rho / (2 * L * (tf + ts))) Filter.atTop (nhds 0) := by
      have hfn : (fun L : ℝ => rho / (2 * L * (tf + ts))) =
          fun L : ℝ => (rho / (2 * (tf + ts))) * L⁻¹ := by
        funext L
        rw [div_eq_mul_inv, div_eq_mul_inv, show 2 * L * (tf + ts) = (2 * (tf + ts)) * L by ring,
          mul_inv]
        ring
      rw [hfn]
      simpa using tendsto_inv_atTop_zero.const_mul (rho / (2 * (tf + ts)))
    exact ⟨hmean, hvar, htend⟩
  · -- Part 3: Sum-product distributivity & soft-WTA feedforward BP correspondence
    intro R K q qfChild _hK hqpos hqfpos
    have hsumprod : ∀ i : Fin K,
        ∑ cfg : Fin R → Fin K, bpFeedforwardJoint q qfChild i cfg =
          bpFeedforwardMarg q qfChild i := by
      intro i
      unfold bpFeedforwardJoint bpFeedforwardMarg
      exact (Fintype.prod_sum (fun r j => q r i j * qfChild r j)).symm
    have hmsg_pos : ∀ r i, 0 < ∑ j : Fin K, q r i j * qfChild r j := by
      intro r i
      exact Finset.sum_pos (fun j _ => mul_pos (hqpos r i j) (hqfpos r j))
        ⟨⟨0, _hK⟩, Finset.mem_univ _⟩
    have hexp : ∀ i : Fin K,
        Real.exp (somaPotential qfChild q i) = bpFeedforwardMarg q qfChild i := by
      intro i
      unfold somaPotential dendriteLogOut bpFeedforwardMarg
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro r _
      have hcomm : ∑ j : Fin K, qfChild r j * q r i j = ∑ j : Fin K, q r i j * qfChild r j :=
        Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      rw [hcomm, Real.exp_log (hmsg_pos r i)]
    refine ⟨hsumprod, hexp, fun i => ?_, ?_, ?_⟩
    · unfold softmaxWTA
      simp_rw [hexp]
    · intro hR1 hqsum hqfsum
      subst hR1
      unfold bpFeedforwardMarg
      have hr0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      simp only [Fin.prod_univ_one]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin K, ∑ k : Fin K, q 0 k j * qfChild 0 j = qfChild 0 j := by
        intro j
        rw [← Finset.sum_mul, hqsum 0 j, one_mul]
      simp_rw [hinner]
      exact hqfsum 0
    · intro hR2 hK2 hqsum hqfsum
      unfold bpFeedforwardMarg
      let m : Fin R → Fin K → ℝ := fun r i => ∑ j : Fin K, q r i j * qfChild r j
      have hmpos : ∀ r i, 0 < m r i := fun r i => hmsg_pos r i
      have hmsum : ∀ r, ∑ i : Fin K, m r i = 1 := by
        intro r
        dsimp [m]
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin K, ∑ i : Fin K, q r i j * qfChild r j = qfChild r j := by
          intro j
          rw [← Finset.sum_mul, hqsum r j, one_mul]
        simp_rw [hinner]
        exact hqfsum r
      exact multi_child_prod_sum_lt_one hR2 hK2 hmpos hmsum

/-! ## Theorem 5: Soft-WTA Learning, Tree-BP Pairwise Identity & Section 4.2 Eq. (48) Erratum -/

theorem solution_soft_wta_message_passing_learning_and_eq48_erratum :
    StatementSoftWTAMessagePassingLearningAndEq48Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact generative M-step expectation, normalization invariance & optimality
    intro K qJoint qMarg θ Z hmarg
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin K, ∑ b : Fin K,
          (if a = i ∧ b = j then 1 / θ i j else 0) * qJoint a b = qJoint i j / θ i j := by
        have hrow : ∀ a : Fin K,
            ∑ b : Fin K, (if a = i ∧ b = j then 1 / θ i j else 0) * qJoint a b =
              if a = i then (1 / θ i j) * qJoint i j else 0 := by
          intro a
          by_cases ha : a = i
          · subst ha; simp
          · simp [ha]
        simp_rw [hrow]
        simp [div_eq_mul_inv, mul_comm]
      have h2 : ∑ a : Fin K, ∑ b : Fin K,
          (if b = j then 1 / Z j else 0) * qJoint a b = qMarg j / Z j := by
        have hrow : ∀ a : Fin K,
            ∑ b : Fin K, (if b = j then 1 / Z j else 0) * qJoint a b =
              (1 / Z j) * qJoint a j := by
          intro a; simp
        simp_rw [hrow]
        rw [← Finset.mul_sum, hmarg j]
        ring
      rw [h1, h2]
    · intro j hθsum
      unfold softThetaUpdate
      rw [Finset.sum_sub_distrib, hmarg j, ← Finset.sum_mul, hθsum, one_mul, sub_self]
    · intro i j hne
      unfold softThetaUpdate
      constructor
      · intro h0
        have heq : qJoint i j = θ i j * qMarg j := sub_eq_zero.mp h0
        exact (eq_div_iff hne).mpr heq.symm
      · intro heq
        rw [heq, div_mul_cancel₀ _ hne, sub_self]
  · -- Part 2: Erratum 6a — Sign inversion of E_Q[e(x,h)] (exact is log P_x - D_KL = -F <= 0)
    intro M Q Pjoint hM hQpos hQsum hPpos
    dsimp only
    set Px : ℝ := ∑ h : Fin M, Pjoint h
    set Ppost : Fin M → ℝ := fun h => Pjoint h / Px
    intro hPx_le
    have hPx_pos : 0 < Px := Finset.sum_pos (fun h _ => hPpos h) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have hPpost_pos : ∀ h, 0 < Ppost h := fun h => div_pos (hPpos h) hPx_pos
    have hPpost_sum : ∑ h : Fin M, Ppost h = 1 := by
      simp only [Ppost, ← Finset.sum_div]
      exact div_self (ne_of_gt hPx_pos)
    have hid : ∑ h : Fin M, Q h * errorTerm Q Pjoint h = Real.log Px - klDiv Q Ppost := by
      unfold errorTerm klDiv
      have hterm : ∀ h : Fin M,
          Q h * (Real.log (Pjoint h) - Real.log (Q h)) =
            Q h * Real.log Px - Q h * Real.log (Q h / Ppost h) := by
        intro h
        have h1 : Real.log (Q h / Ppost h) =
            Real.log (Q h) - (Real.log (Pjoint h) - Real.log Px) := by
          rw [Real.log_div (ne_of_gt (hQpos h)) (ne_of_gt (hPpost_pos h)),
            Real.log_div (ne_of_gt (hPpos h)) (ne_of_gt hPx_pos)]
        rw [h1]; ring
      calc
        ∑ h : Fin M, Q h * (Real.log (Pjoint h) - Real.log (Q h))
            = ∑ h : Fin M, (Q h * Real.log Px - Q h * Real.log (Q h / Ppost h)) :=
              Finset.sum_congr rfl (fun h _ => hterm h)
        _ = (∑ h : Fin M, Q h * Real.log Px) - ∑ h : Fin M, Q h * Real.log (Q h / Ppost h) := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ h : Fin M, Q h) * Real.log Px - ∑ h : Fin M, Q h * Real.log (Q h / Ppost h) := by
              rw [Finset.sum_mul]
        _ = Real.log Px - ∑ h : Fin M, Q h * Real.log (Q h / Ppost h) := by
              rw [hQsum, one_mul]
    have ⟨hkl_nn, hkl_eq⟩ := klDiv_nonneg_and_eq_zero hQpos hQsum hPpost_pos hPpost_sum
    have hlog_np : Real.log Px ≤ 0 := Real.log_nonpos (le_of_lt hPx_pos) hPx_le
    refine ⟨hid, by linarith, ?_⟩
    intro hstrict
    rcases hstrict with hlt1 | ⟨h, hne⟩
    · have hlog_neg : Real.log Px < 0 := Real.log_neg hPx_pos hlt1
      linarith
    · have hkl_pos : 0 < klDiv Q Ppost := by
        rcases lt_or_eq_of_le hkl_nn with hlt | heq
        · exact hlt
        · exfalso; exact hne ((hkl_eq.mp heq.symm) h)
      linarith
  · -- Part 3: Erratum 6b — Covariance decomposition & identical vanishing of Eq. (48) product
    intro M Q e s hQsum hSzero
    dsimp only
    set me : ℝ := ∑ h : Fin M, Q h * e h
    set ms : ℝ := ∑ h : Fin M, Q h * s h
    refine ⟨by rw [hSzero, mul_zero], ?_⟩
    have hexpand : ∑ h : Fin M, Q h * ((e h - me) * (s h - ms)) =
        (∑ h : Fin M, Q h * (e h * s h)) - ms * (∑ h : Fin M, Q h * e h) -
          me * (∑ h : Fin M, Q h * s h) + me * ms * (∑ h : Fin M, Q h) := by
      have hterm : ∀ h : Fin M,
          Q h * ((e h - me) * (s h - ms)) =
            Q h * (e h * s h) - ms * (Q h * e h) - me * (Q h * s h) + me * ms * Q h := by
        intro h; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexpand, hSzero, hQsum]
    simp only [ms, hSzero]
    ring
  · -- Part 4: Concrete 2-state chain counterexample to Section 4.2 Eq. (48)/(50) & E_Q[e] > 0
    dsimp only
    let P : Fin 2 → ℝ := ![3 / 8, 1 / 8]
    let Q : ℝ → Fin 2 → ℝ := fun p => ![p, 1 - p]
    refine ⟨?_, ?_, ?_, fun i => by ring⟩
    · -- E_Q[e] < 0 at p = 1/4
      have h1 : ∑ h : Fin 2, Q (1 / 4) h * errorTerm (Q (1 / 4)) P h =
          (1 / 4 : ℝ) * Real.log (3 / 2) + (3 / 4 : ℝ) * Real.log (1 / 6) := by
        unfold errorTerm
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Q, P]
        have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
        rw [h34]
        have hl1 : Real.log (3 / 8 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log (3 / 2 : ℝ) := by
          rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
        have hl2 : Real.log (1 / 8 : ℝ) - Real.log (3 / 4 : ℝ) = Real.log (1 / 6 : ℝ) := by
          rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
        rw [hl1, hl2]
      rw [h1]
      have hcomb : (1 / 4 : ℝ) * Real.log (3 / 2) + (3 / 4 : ℝ) * Real.log (1 / 6) =
          (1 / 4 : ℝ) * Real.log (1 / 144) := by
        have h144 : (1 / 144 : ℝ) = (3 / 2 : ℝ) * (1 / 6 : ℝ) ^ 3 := by norm_num
        rw [h144, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      rw [hcomb]
      exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    · -- HasDerivAt (fun p => -freeEnergy (Q p) P) (log 9) (1/4)
      have hfun : (fun p : ℝ => -freeEnergy (Q p) P) =
          fun p : ℝ => -(p * (Real.log p - Real.log (3 / 8)) +
            (1 - p) * (Real.log (1 - p) - Real.log (1 / 8))) := by
        funext p
        unfold freeEnergy
        simp [Fin.sum_univ_two, Q, P]
      rw [hfun]
      have hd1 : HasDerivAt (fun p : ℝ => p * (Real.log p - Real.log (3 / 8)))
          (Real.log (1 / 4) - Real.log (3 / 8) + 1) (1 / 4) := by
        have hlog : HasDerivAt (fun p : ℝ => Real.log p - Real.log (3 / 8)) ((1 / 4 : ℝ)⁻¹) (1 / 4) :=
          (Real.hasDerivAt_log (by norm_num)).sub_const _
        have hmul := (hasDerivAt_id' (1 / 4 : ℝ)).fun_mul hlog
        exact hmul.congr_deriv (by norm_num)
      have hd2 : HasDerivAt (fun p : ℝ => (1 - p) * (Real.log (1 - p) - Real.log (1 / 8)))
          (-(Real.log (3 / 4) - Real.log (1 / 8) + 1)) (1 / 4) := by
        have hlin : HasDerivAt (fun p : ℝ => 1 - p) (-1) (1 / 4) := by
          simpa using (hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (1 / 4 : ℝ))
        have hlog : HasDerivAt (fun p : ℝ => Real.log (1 - p) - Real.log (1 / 8))
            ((-1) / (1 - 1 / 4 : ℝ)) (1 / 4) :=
          (hlin.log (by norm_num)).sub_const _
        have hmul := hlin.fun_mul hlog
        exact hmul.congr_deriv (by norm_num; ring)
      refine (hd1.fun_add hd2).neg.congr_deriv ?_
      have hlog9 : Real.log (9 : ℝ) =
          Real.log (3 / 8 : ℝ) - Real.log (1 / 8 : ℝ) + Real.log (3 / 4 : ℝ) - Real.log (1 / 4 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          show (3 / 8 : ℝ) / (1 / 8 : ℝ) = 3 by norm_num,
          add_sub_assoc, ← Real.log_div (by norm_num) (by norm_num),
          show (3 / 4 : ℝ) / (1 / 4 : ℝ) = 3 by norm_num,
          ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    · exact Real.log_pos (by norm_num)
  · -- Part 5: Exact Tree-BP pairwise belief identity (first line of Eqs. (53)-(54))
    intro K cu cv psi hK hcu hcv hpsi
    dsimp only
    set m_uv : Fin K → ℝ := fun j => ∑ i : Fin K, psi i j * cu i
    set m_vu : Fin K → ℝ := fun i => ∑ j : Fin K, psi i j * cv j
    set Zuv : ℝ := ∑ i : Fin K, ∑ j : Fin K, psi i j * cu i * cv j
    set qu : Fin K → ℝ := fun i => cu i * m_vu i / Zuv
    set qv : Fin K → ℝ := fun j => cv j * m_uv j / Zuv
    set quv : Fin K → Fin K → ℝ := fun i j => psi i j * cu i * cv j / Zuv
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hm_uv_pos : ∀ j, 0 < m_uv j := fun j =>
      Finset.sum_pos (fun i _ => mul_pos (hpsi i j) (hcu i)) hne
    have hm_vu_pos : ∀ i, 0 < m_vu i := fun i =>
      Finset.sum_pos (fun j _ => mul_pos (hpsi i j) (hcv j)) hne
    have hZuv_pos : 0 < Zuv :=
      Finset.sum_pos (fun i _ => Finset.sum_pos
        (fun j _ => mul_pos (mul_pos (hpsi i j) (hcu i)) (hcv j)) hne) hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [← Finset.sum_div]
      exact div_self (ne_of_gt hZuv_pos)
    · intro i
      simp only [← Finset.sum_div, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _; ring
    · intro j
      simp only [← Finset.sum_div, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; ring
    · intro i j
      have hmuv : ∑ x : Fin K, psi x j * cu x ≠ 0 := ne_of_gt (hm_uv_pos j)
      have hmvu : ∑ x : Fin K, psi i x * cv x ≠ 0 := ne_of_gt (hm_vu_pos i)
      have hZne : ∑ x : Fin K, ∑ y : Fin K, psi x y * cu x * cv y ≠ 0 := ne_of_gt hZuv_pos
      field_simp [hZne, hmuv, hmvu]
  · -- Part 6: Concrete 2-node chain counterexample for cavity substitution in Eq. (54)
    dsimp only
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · -- Part 7: Eq. (55) steady-state independent-Poisson STDP expectation
    intro rho_post rho_pre ta tb hta htb hne
    rw [MeasureTheory.integral_const_mul, integral_unitDoubleExpKernel_Ioi hta htb hne, mul_one]

end BioProblems.StructuredMeanFieldWTASpiking
