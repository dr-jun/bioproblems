import BioProblems.Statements.WorkingMemoryRNNLimitCycles

/-!
# Proofs for Trained Recurrent Neural Networks Develop Phase-Locked Limit Cycles in a Working Memory Task

Complete machine-checked Lean 4 proofs for Matthijs Pals, Jakob H. Macke, and Omri Barak (2024),
*PLoS Computational Biology* 20(2): e1011852
(DOI:10.1371/journal.pcbi.1011852, PMC10868787, PMID:38315736).
-/

namespace BioProblems.WorkingMemoryRNNLimitCycles

/-! ## Elementary trig, calculus, and integral helpers -/

private lemma sin_nat_mul_two_pi (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  have h : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_nat_mul_pi]

private lemma cos_nat_mul_two_pi (n : ℕ) : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
  have h : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]

private lemma arctan_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.arctan x := by
  rw [← Real.arctan_zero]
  exact Real.arctan_strictMono hx

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hp1 : 0 < Real.exp x := Real.exp_pos x
  have hp2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hsum : 0 < (Real.exp x + Real.exp (-x)) / 2 := by linarith
  rw [abs_div, abs_of_pos hsum, div_lt_one hsum, abs_lt]
  constructor <;> linarith

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.cos y - (1 - y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · linarith [h x hx]
    · have := h (-x) (by linarith)
      rw [Real.cos_neg, neg_sq] at this
      linarith
  intro y hy
  have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => by
    have hd : ∀ u : ℝ, HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos u) u := fun u =>
      (hasDerivAt_id' u).fun_sub (Real.hasDerivAt_sin u)
    have hmono : MonotoneOn (fun s => s - Real.sin s) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
        (fun u _ => by rw [(hd u).deriv]; linarith [Real.cos_le_one u])
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simp at this
    linarith
  have hd2 : ∀ u : ℝ, HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (u - Real.sin u) u :=
    fun u => by
      have h1 := (Real.hasDerivAt_cos u).fun_sub
        ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 u).div_const 2))
      exact h1.congr_deriv (by norm_num; ring)
  have hmono2 : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd2 u).continuousAt.continuousWithinAt)
      (fun u _ => (hd2 u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hd2 u).deriv]
        linarith [hsin u (le_of_lt (by simpa [interior_Ici] using hu))])
  have := hmono2 (Set.mem_Ici.mpr (le_refl 0)) hy hy
  simp at this
  linarith

private lemma jordan_sin_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  let h : ℝ → ℝ := fun t => Real.sin t - (2 / Real.pi) * t
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.cos t - 2 / Real.pi) t := fun t =>
    ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).const_mul (2 / Real.pi))).congr_deriv
      (by ring)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_lt1 : 2 / Real.pi < 1 := (div_lt_one hpi).mpr (by linarith [Real.pi_gt_three])
  have hc_pos : 0 < 2 / Real.pi := by positivity
  set c := Real.arccos (2 / Real.pi)
  have hc_mem0 : 0 < c := by
    unfold c
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) hc_lt1 (le_refl 1)
  have hc_mem1 : c < Real.pi / 2 := by
    unfold c
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hc_pos (le_of_lt hc_lt1)
  have hcos_c : Real.cos c = 2 / Real.pi := Real.cos_arccos (by linarith) (le_of_lt hc_lt1)
  have hmono_l : MonotoneOn h (Set.Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have hmem : t ∈ Set.Ioo 0 c := by simpa [interior_Icc] using ht
        have hge : Real.cos c ≤ Real.cos t :=
          Real.antitoneOn_cos ⟨le_of_lt hmem.1, by linarith [hmem.2, hc_mem1, hpi]⟩
            ⟨le_of_lt hc_mem0, by linarith [hc_mem1, hpi]⟩ (le_of_lt hmem.2)
        linarith)
  have hanti_r : AntitoneOn h (Set.Icc c (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc c (Real.pi / 2))
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have hmem : t ∈ Set.Ioo c (Real.pi / 2) := by simpa [interior_Icc] using ht
        have hle : Real.cos t ≤ Real.cos c :=
          Real.antitoneOn_cos ⟨le_of_lt hc_mem0, by linarith [hc_mem1, hpi]⟩
            ⟨by linarith [hmem.1, hc_mem0], by linarith [hmem.2, hpi]⟩ (le_of_lt hmem.1)
        linarith)
  have h0 : h 0 = 0 := by simp [h]
  have hpi2 : h (Real.pi / 2) = 0 := by
    simp only [h, Real.sin_pi_div_two]
    field_simp [ne_of_gt hpi]; ring
  rcases le_or_gt x c with hxc | hcx
  · have := hmono_l ⟨le_refl 0, le_of_lt hc_mem0⟩ ⟨hx0, hxc⟩ hx0
    linarith
  · have := hanti_r ⟨le_of_lt hcx, hx1⟩ ⟨le_of_lt hc_mem1, le_refl _⟩ hx1
    linarith

private lemma deriv_nonneg_of_left_le {f : ℝ → ℝ} {a d : ℝ}
    (ha : 0 < a) (hd : HasDerivAt f d a)
    (hle : ∀ t : ℝ, 0 ≤ t → t < a → f t ≤ f a) : 0 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hlim : Filter.Tendsto (fun t : ℝ => (f t - f a) / (t - a)) (nhdsWithin a (Set.Iio a))
      (nhds d) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    exact (h1.mono_left (nhdsWithin_mono a (fun x (hx : x < a) => ne_of_lt hx))).congr
      (fun x => by simp [slope_def_field])
  have hev1 : ∀ᶠ t in nhdsWithin a (Set.Iio a), (f t - f a) / (t - a) < 0 :=
    hlim.eventually (Iio_mem_nhds hlt)
  have hev2 : ∀ᶠ t in nhdsWithin a (Set.Iio a), t ∈ Set.Ioo (0 : ℝ) a :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ha)) self_mem_nhdsWithin
  have hev := hev1.and hev2
  rcases hev.exists with ⟨t, hquot, ht0, hta⟩
  have hsub : t - a < 0 := by linarith
  have hft : f a < f t := by
    have := mul_pos_of_neg_of_neg hquot hsub
    rw [div_mul_cancel₀ _ (ne_of_lt hsub)] at this
    linarith
  linarith [hle t (le_of_lt ht0) hta]

private lemma eq_of_cos_sin_eq_Ico {th1 th2 : ℝ}
    (h1a : 0 ≤ th1) (h1b : th1 < 2 * Real.pi)
    (h2a : 0 ≤ th2) (h2b : th2 < 2 * Real.pi)
    (hc : Real.cos th1 = Real.cos th2) (hs : Real.sin th1 = Real.sin th2) :
    th1 = th2 := by
  rcases le_or_gt th1 Real.pi with h1 | h1 <;> rcases le_or_gt th2 Real.pi with h2 | h2
  · exact Real.injOn_cos ⟨h1a, h1⟩ ⟨h2a, h2⟩ hc
  · have hsin1 : 0 ≤ Real.sin th1 := Real.sin_nonneg_of_nonneg_of_le_pi h1a h1
    have hsin2 : Real.sin th2 < 0 := by
      have hpos : 0 < Real.sin (th2 - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos
      linarith
    linarith
  · have hsin2 : 0 ≤ Real.sin th2 := Real.sin_nonneg_of_nonneg_of_le_pi h2a h2
    have hsin1 : Real.sin th1 < 0 := by
      have hpos : 0 < Real.sin (th1 - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos
      linarith
    linarith
  · have heq : 2 * Real.pi - th1 = 2 * Real.pi - th2 := by
      apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hc]
    linarith

private lemma tendsto_exp_neg_div_atTop {tau : ℝ} (htau : 0 < tau) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-t / tau)) Filter.atTop (nhds 0) := by
  have hneg : -(1 / tau) < 0 := neg_lt_zero.mpr (one_div_pos.mpr htau)
  have h1 : Filter.Tendsto (fun t : ℝ => -(1 / tau) * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id
  refine (Real.tendsto_exp_atBot.comp h1).congr (fun t => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  ring

private lemma integral_sin_sq_two_pi :
    ∫ th in (0 : ℝ)..(2 * Real.pi), (Real.sin th) ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun th => th / 2 - Real.sin (2 * th) / 4
  have hF : ∀ th ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F ((Real.sin th) ^ 2) th := by
    intro th _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) th := (hasDerivAt_id' th).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * th) / 2) th := by
      have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 th := by
        simpa using (hasDerivAt_id' th).const_mul (2 : ℝ)
      exact (((Real.hasDerivAt_sin (2 * th)).comp th hmul).div_const 4).congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by
      rw [Real.cos_two_mul, Real.cos_sq']
      ring)
  have hint : IntervalIntegrable (fun th : ℝ => (Real.sin th) ^ 2) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, mul_zero, zero_div, Real.sin_zero, sub_zero]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi := by ring
    rw [this, Real.sin_nat_mul_pi]
  rw [h4pi]
  ring

/-! ## Theorem 1: Low-rank reduction, filtered oscillation, trapping region, & Erratum 1 -/

theorem solution_low_rank_reduction_filtered_oscillation_and_toroid_audit :
    StatementLowRankReductionFilteredOscillationAndToroidAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact orthogonal subspace reduction (Eqs. 1-2, 4, 8, e029-e034)
    intro N tau alpha1 alpha2 m1 m2 Iperp n1 n2 k1 k2 v u t _htN htau
      hm12 hm1I hm2I hm1 hm2 hI Iosc x hk1 hk2 hv
    have hdot_lin : ∀ (a : Fin N → ℝ),
        dot a (x t) = k1 t * dot a m1 + k2 t * dot a m2 + v t * dot a Iperp := by
      intro a
      simp only [dot, x, rank2State]
      calc ∑ j : Fin N, a j * (m1 j * k1 t + m2 j * k2 t + Iperp j * v t)
          = ∑ j : Fin N, (k1 t * (a j * m1 j) + k2 t * (a j * m2 j) + v t * (a j * Iperp j)) := by
              refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = (∑ j : Fin N, k1 t * (a j * m1 j)) + (∑ j : Fin N, k2 t * (a j * m2 j)) +
              ∑ j : Fin N, v t * (a j * Iperp j) := by
              simp only [Finset.sum_add_distrib]
        _ = k1 t * (∑ j : Fin N, a j * m1 j) + k2 t * (∑ j : Fin N, a j * m2 j) +
              v t * ∑ j : Fin N, a j * Iperp j := by
              simp only [← Finset.mul_sum]
    have hsym : ∀ (a b : Fin N → ℝ), dot a b = dot b a := fun a b => by
      simp only [dot]; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdot_lin m1, hm12, hm1I]; field_simp [hm1]; ring
    · rw [hdot_lin m2, hsym m2 m1, hm12, hm2I]; field_simp [hm2]; ring
    · rw [hdot_lin Iperp, hsym Iperp m1, hsym Iperp m2, hm1I, hm2I]; field_simp [hI]; ring
    · intro j
      have hd := ((hk1.const_mul (m1 j)).fun_add (hk2.const_mul (m2 j))).fun_add
        (hv.const_mul (Iperp j))
      refine hd.congr_deriv ?_
      simp only [kappaRHS, rank2RHS, Iosc]
      have hxj : x t j = m1 j * k1 t + m2 j * k2 t + Iperp j * v t := rfl
      rw [hxj]
      have htau_ne : tau ≠ 0 := ne_of_gt htau
      field_simp [htau_ne]
      ring
  · -- Part 2: Closed-form low-pass filtered sinusoidal drive (e037)
    intro A tau omega c htau
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      set R := Real.sqrt ((omega * tau) ^ 2 + 1)
      have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
      have hRne : R ≠ 0 := ne_of_gt hRpos
      have htau_ne : tau ≠ 0 := ne_of_gt htau
      have harg : HasDerivAt (fun s : ℝ => omega * s - Real.arctan (omega * tau)) omega t := by
        have h1 : HasDerivAt (fun s : ℝ => omega * s) omega t := by
          simpa using (hasDerivAt_id' t).const_mul omega
        exact h1.sub_const (Real.arctan (omega * tau))
      have h1 : HasDerivAt (fun s : ℝ => (A / R) * Real.sin (omega * s - Real.arctan (omega * tau)))
          ((A / R) * (Real.cos (omega * t - Real.arctan (omega * tau)) * omega)) t :=
        ((Real.hasDerivAt_sin _).comp t harg).const_mul (A / R)
      have h2 : HasDerivAt (fun s : ℝ => c * Real.exp (-s / tau))
          (c * (Real.exp (-t / tau) * (-1 / tau))) t := by
        have hlin : HasDerivAt (fun s : ℝ => -s / tau) (-1 / tau) t := by
          simpa using (hasDerivAt_id' t).fun_neg.div_const tau
        exact ((Real.hasDerivAt_exp _).comp t hlin).const_mul c
      refine (h1.fun_add h2).congr_deriv ?_
      simp only [filteredOsc]
      have hcos_at : Real.cos (Real.arctan (omega * tau)) = 1 / R := by
        rw [Real.cos_arctan, show 1 + (omega * tau) ^ 2 = (omega * tau) ^ 2 + 1 by ring]
      have hsin_at : Real.sin (Real.arctan (omega * tau)) = (omega * tau) / R := by
        rw [Real.sin_arctan, show 1 + (omega * tau) ^ 2 = (omega * tau) ^ 2 + 1 by ring]
      have htrig :
          Real.sin (Real.arctan (omega * tau)) * Real.cos (omega * t - Real.arctan (omega * tau)) +
          Real.cos (Real.arctan (omega * tau)) * Real.sin (omega * t - Real.arctan (omega * tau)) =
          Real.sin (omega * t) := by
        rw [← Real.sin_add]
        congr 1; ring
      rw [hsin_at, hcos_at] at htrig
      have hlin_id :
          (omega * tau) * Real.cos (omega * t - Real.arctan (omega * tau)) +
            Real.sin (omega * t - Real.arctan (omega * tau)) =
          R * Real.sin (omega * t) := by
        have h := congr_arg (fun z => R * z) htrig
        have hL : R * (omega * tau / R * Real.cos (omega * t - Real.arctan (omega * tau)) +
            1 / R * Real.sin (omega * t - Real.arctan (omega * tau))) =
            (omega * tau) * Real.cos (omega * t - Real.arctan (omega * tau)) +
            Real.sin (omega * t - Real.arctan (omega * tau)) := by
          field_simp [hRne]
        linarith
      have hmain :
          A / R * (Real.cos (omega * t - Real.arctan (omega * tau)) * omega) +
            c * (Real.exp (-t / tau) * (-1 / tau)) =
          (-(A / R * Real.sin (omega * t - Real.arctan (omega * tau)) + c * Real.exp (-t / tau)) +
            A * Real.sin (omega * t)) / tau := by
        field_simp [htau_ne, hRne]
        linear_combination A * hlin_id
      exact hmain
    · intro hom
      exact ⟨arctan_pos_of_pos (mul_pos hom htau), Real.arctan_lt_pi_div_two _⟩
    · intro om1 om2 hom1 hlt
      have h1 : 0 < Real.sqrt ((om1 * tau) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsq : (om1 * tau) ^ 2 + 1 < (om2 * tau) ^ 2 + 1 := by
        have : om1 * tau < om2 * tau := mul_lt_mul_of_pos_right hlt htau
        nlinarith [mul_nonneg hom1 (le_of_lt htau)]
      exact one_div_lt_one_div_of_lt h1 (Real.sqrt_lt_sqrt (by positivity) hsq)
    · simpa [mul_zero] using (tendsto_exp_neg_div_atTop htau).const_mul c
  · -- Part 3: LFP RMS normalization (e021)
    rw [integral_sin_sq_two_pi]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsimp : (1 / (2 * Real.pi)) * Real.pi = 1 / 2 := by field_simp [hpi]
    rw [hsimp, Real.sqrt_div (by norm_num), Real.sqrt_one]
  · -- Part 4: Global trapping barrier (e043) and ODE positive invariance
    intro N tau alpha1 A rTilde n1 x k1 u hN htau _hA B1 hu hk1
    have hbound : ∀ t : ℝ, 0 ≤ t →
        |(1 / (N : ℝ)) * dot n1 (fun j => Real.tanh (x t j)) + alpha1 * u t| ≤ B1 := by
      intro t ht
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdot : |dot n1 (fun j => Real.tanh (x t j))| ≤ l1Norm n1 := by
        simp only [dot, l1Norm]
        calc |∑ j : Fin N, n1 j * Real.tanh (x t j)|
            ≤ ∑ j : Fin N, |n1 j * Real.tanh (x t j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, |n1 j| := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (le_of_lt (abs_tanh_lt_one _))
      have h1 : |(1 / (N : ℝ)) * dot n1 (fun j => Real.tanh (x t j))| ≤
          (1 / (N : ℝ)) * l1Norm n1 := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
        exact mul_le_mul_of_nonneg_left hdot (le_of_lt (one_div_pos.mpr hNpos))
      have h2 : |alpha1 * u t| ≤ |alpha1| * A := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hu t ht) (abs_nonneg _)
      calc |(1 / (N : ℝ)) * dot n1 (fun j => Real.tanh (x t j)) + alpha1 * u t|
          ≤ |(1 / (N : ℝ)) * dot n1 (fun j => Real.tanh (x t j))| + |alpha1 * u t| :=
            abs_add_le _ _
        _ ≤ B1 := by linarith
    have hupper : ∀ t : ℝ, 0 ≤ t → B1 < k1 t → kappaRHS tau n1 alpha1 (x t) (k1 t) (u t) < 0 := by
      intro t ht hk
      have hb := (abs_le.mp (hbound t ht)).2
      unfold kappaRHS
      exact div_neg_of_neg_of_pos (by linarith) htau
    have hlower : ∀ t : ℝ, 0 ≤ t → k1 t < -B1 → 0 < kappaRHS tau n1 alpha1 (x t) (k1 t) (u t) := by
      intro t ht hk
      have hb := (abs_le.mp (hbound t ht)).1
      unfold kappaRHS
      exact div_pos (by linarith) htau
    refine ⟨hupper, hlower, ?_⟩
    intro hk0 hBr t1 ht1
    by_contra hge
    push Not at hge
    let S : Set ℝ := Set.Icc 0 t1 ∩ k1 ⁻¹' Set.Ici rTilde
    have hcont : ContinuousOn k1 (Set.Icc 0 t1) :=
      fun s hs => (hk1 s hs.1).continuousAt.continuousWithinAt
    have hSclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := ⟨t1, ⟨ht1, le_refl t1⟩, hge⟩
    have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set tStar := sInf S
    have htStar_mem : tStar ∈ S := hSclosed.csInf_mem hSne hSbdd
    have htStar_pos : 0 < tStar := by
      rcases lt_or_eq_of_le htStar_mem.1.1 with h | h
      · exact h
      · exfalso
        have hk0_ge : rTilde ≤ k1 0 := by simpa [h] using htStar_mem.2
        linarith
    have hle_left : ∀ s : ℝ, 0 ≤ s → s < tStar → k1 s ≤ k1 tStar := by
      intro s hs0 hslt
      have hnot : s ∉ S := fun hs => not_le_of_gt hslt (csInf_le hSbdd hs)
      have hlt_r : k1 s < rTilde := by
        by_contra hge_r
        push Not at hge_r
        exact hnot ⟨⟨hs0, le_trans (le_of_lt hslt) htStar_mem.1.2⟩, hge_r⟩
      exact le_trans (le_of_lt hlt_r) htStar_mem.2
    have hd_nonneg : 0 ≤ kappaRHS tau n1 alpha1 (x tStar) (k1 tStar) (u tStar) :=
      deriv_nonneg_of_left_le htStar_pos (hk1 tStar htStar_mem.1.1) hle_left
    have hd_neg : kappaRHS tau n1 alpha1 (x tStar) (k1 tStar) (u tStar) < 0 :=
      hupper tStar htStar_mem.1.1 (lt_of_lt_of_le hBr htStar_mem.2)
    linarith
  · -- Part 5: Injectivity of toroidal coordinate transform (e040)
    intro rTilde k1 k2 theta k1' k2' theta' hk1 hk1' ht0 ht2 ht0' ht2' heq
    simp only [toroidalMap, Prod.mk.injEq] at heq
    rcases heq with ⟨hx, hy, hz⟩
    have hrpos : 0 < rTilde - k1 := by linarith
    have hrpos' : 0 < rTilde - k1' := by linarith
    have hsq : (rTilde - k1) ^ 2 = (rTilde - k1') ^ 2 := by
      have h1 : (Real.cos theta * (rTilde - k1)) ^ 2 + (Real.sin theta * (rTilde - k1)) ^ 2 =
          (rTilde - k1) ^ 2 := by
        calc (Real.cos theta * (rTilde - k1)) ^ 2 + (Real.sin theta * (rTilde - k1)) ^ 2
            = (Real.cos theta ^ 2 + Real.sin theta ^ 2) * (rTilde - k1) ^ 2 := by ring
          _ = (rTilde - k1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      have h2 : (Real.cos theta' * (rTilde - k1')) ^ 2 + (Real.sin theta' * (rTilde - k1')) ^ 2 =
          (rTilde - k1') ^ 2 := by
        calc (Real.cos theta' * (rTilde - k1')) ^ 2 + (Real.sin theta' * (rTilde - k1')) ^ 2
            = (Real.cos theta' ^ 2 + Real.sin theta' ^ 2) * (rTilde - k1') ^ 2 := by ring
          _ = (rTilde - k1') ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      rw [hx, hy] at h1
      linarith
    have hk_eq : k1 = k1' := by nlinarith
    subst hk_eq
    have hc : Real.cos theta = Real.cos theta' := mul_right_cancel₀ (ne_of_gt hrpos) hx
    have hs : Real.sin theta = Real.sin theta' := mul_right_cancel₀ (ne_of_gt hrpos) hy
    exact ⟨rfl, hz, eq_of_cos_sin_eq_Ico ht0 ht2 ht0' ht2' hc hs⟩
  · -- Part 6: Failure of toroidal injectivity when rTilde - k1 vanishes or changes sign
    intro rTilde delta
    simp [toroidalMap, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]
  · -- Part 7: Verbatim Erratum 1 refutation (e042 vs e044)
    intro rTilde k1_0 _B1 hgt _
    linarith

/-! ## Theorem 2: Poincaré map, Floquet multipliers, Liouville formula, & Erratum 2 -/

private lemma hasDerivAt_det2 (A M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (hd : ∀ i j : Fin 2, HasDerivAt (fun s => M s i j) ((A t * M t) i j) t) :
    HasDerivAt (fun s => (M s).det) ((A t).trace * (M t).det) t := by
  have hfn : (fun s => (M s).det) =
      fun s => M s 0 0 * M s 1 1 - M s 0 1 * M s 1 0 := by
    funext s; exact Matrix.det_fin_two (M s)
  rw [hfn]
  have h1 := ((hd 0 0).fun_mul (hd 1 1)).fun_sub ((hd 0 1).fun_mul (hd 1 0))
  refine h1.congr_deriv ?_
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma jury_2d_criterion (T D : ℝ) :
    (∀ z : ℂ, z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0 → ‖z‖ < 1) ↔
      (|T| < 1 + D ∧ D < 1) := by
  rcases le_or_gt 0 (T ^ 2 - 4 * D) with hdisc | hdisc
  · -- Real roots case
    set s := Real.sqrt (T ^ 2 - 4 * D)
    have hs_sq : s ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    set r1 : ℝ := (T + s) / 2
    set r2 : ℝ := (T - s) / 2
    have hsum_real : r1 + r2 = T := by simp only [r1, r2]; ring
    have hprod_real : r1 * r2 = D := by simp only [r1, r2]; nlinarith [hs_sq]
    have hfac : ∀ z : ℂ,
        z ^ 2 - (T : ℂ) * z + (D : ℂ) = (z - (r1 : ℂ)) * (z - (r2 : ℂ)) := by
      intro z
      have hr : (r1 : ℂ) + (r2 : ℂ) = (T : ℂ) := by exact_mod_cast hsum_real
      have hp : (r1 : ℂ) * (r2 : ℂ) = (D : ℂ) := by exact_mod_cast hprod_real
      rw [← hr, ← hp]; ring
    have hroots : (∀ z : ℂ, z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0 → ‖z‖ < 1) ↔
        (|r1| < 1 ∧ |r2| < 1) := by
      constructor
      · intro h
        have h1 := h r1 (by rw [hfac]; simp)
        have h2 := h r2 (by rw [hfac]; simp)
        simpa [Complex.norm_real] using And.intro h1 h2
      · intro ⟨h1, h2⟩ z hz
        rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
        rcases hz with rfl | rfl <;> simpa [Complex.norm_real]
    rw [hroots]
    constructor
    · intro ⟨h1, h2⟩
      rw [abs_lt] at h1 h2 ⊢
      have hm1 : 0 < (1 - r1) * (1 - r2) := mul_pos (by linarith) (by linarith)
      have hp1 : 0 < (1 + r1) * (1 + r2) := mul_pos (by linarith) (by linarith)
      have hDlt : D < 1 := by nlinarith [hprod_real, h1.1, h1.2, h2.1, h2.2]
      exact ⟨⟨by nlinarith [hp1, hsum_real, hprod_real],
              by nlinarith [hm1, hsum_real, hprod_real]⟩, hDlt⟩
    · intro ⟨hT, hD⟩
      rw [abs_lt] at hT
      have h1m : 0 < (1 - r1) * (1 - r2) := by nlinarith [hsum_real, hprod_real, hT.2]
      have h1p : 0 < (1 + r1) * (1 + r2) := by nlinarith [hsum_real, hprod_real, hT.1]
      have hle : r2 ≤ r1 := by simp only [r1, r2]; linarith
      have hr1_lt : r1 < 1 := by
        by_contra hge; push Not at hge
        have hr2_gt : 1 < r2 := by nlinarith
        linarith
      have hr2_gt : -1 < r2 := by
        by_contra hle2; push Not at hle2
        have hr1_lt2 : r1 < -1 := by nlinarith
        linarith
      exact ⟨abs_lt.mpr ⟨by linarith, hr1_lt⟩, abs_lt.mpr ⟨hr2_gt, by linarith⟩⟩
  · -- Complex conjugate roots case
    set s := Real.sqrt (4 * D - T ^ 2)
    have hs_sq : s ^ 2 = 4 * D - T ^ 2 := Real.sq_sqrt (by linarith)
    let z1 : ℂ := ⟨T / 2, s / 2⟩
    let z2 : ℂ := ⟨T / 2, -(s / 2)⟩
    have hfac : ∀ z : ℂ, z ^ 2 - (T : ℂ) * z + (D : ℂ) = (z - z1) * (z - z2) := by
      intro z
      have hsum : z1 + z2 = (T : ℂ) := by
        apply Complex.ext
        · simp only [z1, z2, Complex.add_re, Complex.ofReal_re]; ring
        · simp only [z1, z2, Complex.add_im, Complex.ofReal_im]; ring
      have hprod : z1 * z2 = (D : ℂ) := by
        apply Complex.ext
        · simp only [z1, z2, Complex.mul_re, Complex.ofReal_re]
          nlinarith [hs_sq]
        · simp only [z1, z2, Complex.mul_im, Complex.ofReal_im]
          ring
      rw [← hsum, ← hprod]; ring
    have hnorm1 : ‖z1‖ ^ 2 = D := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z1]
      nlinarith [hs_sq]
    have hnorm2 : ‖z2‖ ^ 2 = D := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z2]
      nlinarith [hs_sq]
    have hDpos : 0 < D := by nlinarith
    have hroots : (∀ z : ℂ, z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0 → ‖z‖ < 1) ↔ D < 1 := by
      constructor
      · intro h
        have h1 := h z1 (by rw [hfac]; simp)
        nlinarith [norm_nonneg z1, hnorm1]
      · intro hD z hz
        rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
        rcases hz with rfl | rfl
        · nlinarith [norm_nonneg z1, hnorm1]
        · nlinarith [norm_nonneg z2, hnorm2]
    rw [hroots]
    constructor
    · intro hD
      refine ⟨?_, hD⟩
      rw [abs_lt]
      have hsq : T ^ 2 < (1 + D) ^ 2 := by nlinarith
      constructor <;> nlinarith
    · exact And.right

theorem solution_poincare_map_floquet_stability_and_eq9_audit :
    StatementPoincareMapFloquetStabilityAndEq9Audit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: 2x2 variational monodromy integral & Liouville's determinant formula
    intro T A M hT hAcont hM0 hMd
    have hMcont : ∀ i j : Fin 2, ContinuousOn (fun t => M t i j) (Set.Icc 0 T) :=
      fun i j t ht => (hMd t ht i j).continuousAt.continuousWithinAt
    have hAMcont : ∀ i j : Fin 2, ContinuousOn (fun t => (A t * M t) i j) (Set.Icc 0 T) := by
      intro i j
      have hfn : (fun t => (A t * M t) i j) =
          fun t => A t i 0 * M t 0 j + A t i 1 * M t 1 j := by
        funext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfn]
      exact ((hAcont i 0).mul (hMcont 0 j)).add ((hAcont i 1).mul (hMcont 1 j))
    constructor
    · intro i j
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => M s i j) (f' := fun s => (A s * M s) i j)
        (fun t ht => hMd t (by simpa [Set.uIcc_of_le hT] using ht) i j)
        ((hAMcont i j).intervalIntegrable_of_Icc hT)
      rw [hM0] at hftc
      linarith
    · -- Liouville determinant formula via integrating factor on [0, T]
      have htr_cont : ContinuousOn (fun s => (A s).trace) (Set.Icc 0 T) := by
        have hfn : (fun s => (A s).trace) = fun s => A s 0 0 + A s 1 1 := by
          funext s; exact Matrix.trace_fin_two (A s)
        rw [hfn]
        exact (hAcont 0 0).add (hAcont 1 1)
      let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (A s).trace
      let g : ℝ → ℝ := fun t => (M t).det * Real.exp (-(I t))
      have hdet_cont : ContinuousOn (fun t => (M t).det) (Set.Icc 0 T) := by
        have hfn : (fun t => (M t).det) = fun t => M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0 := by
          funext t; exact Matrix.det_fin_two (M t)
        rw [hfn]
        exact ((hMcont 0 0).mul (hMcont 1 1)).sub ((hMcont 0 1).mul (hMcont 1 0))
      have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
        have h1 : IntervalIntegrable (fun s => (A s).trace) MeasureTheory.volume 0 T :=
          htr_cont.intervalIntegrable_of_Icc hT
        have hprim := intervalIntegral.continuousOn_primitive_interval' h1 Set.left_mem_uIcc
        simpa [Set.uIcc_of_le hT, I] using hprim
      have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
        hdet_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)
      have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt g 0 t := by
        intro t ht
        have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
        have hnhds : Set.Icc 0 T ∈ nhds t := Icc_mem_nhds ht.1 ht.2
        have hI_deriv : HasDerivAt I ((A t).trace) t := by
          apply intervalIntegral.integral_hasDerivAt_right
          · exact (htr_cont.mono (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hT) htIcc)).intervalIntegrable
          · exact (htr_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
          · exact htr_cont.continuousAt hnhds
        have hdet_deriv : HasDerivAt (fun s => (M s).det) ((A t).trace * (M t).det) t :=
          hasDerivAt_det2 A M t (hMd t htIcc)
        have hexp_deriv : HasDerivAt (fun s => Real.exp (-(I s)))
            (Real.exp (-(I t)) * (-(A t).trace)) t :=
          hI_deriv.fun_neg.exp
        exact (hdet_deriv.fun_mul hexp_deriv).congr_deriv (by ring)
      have hg_eq : g T = g 0 := by
        rcases eq_or_lt_of_le hT with rfl | hTpos
        · rfl
        · by_contra hne
          obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hTpos hg_cont
            (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt)
          rw [(hg_deriv c hc).deriv] at hslope
          have hsub : g T - g 0 = 0 := by
            have := congr_arg (fun z => z * (T - 0)) hslope
            simp only [zero_mul] at this
            rw [div_mul_cancel₀ _ (by linarith)] at this
            exact this.symm
          exact hne (sub_eq_zero.mp hsub)
      have hg0 : g 0 = 1 := by
        simp [g, I, hM0]
      rw [hg0] at hg_eq
      calc (M T).det = g T * Real.exp (I T) := by
            simp only [g]
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = 1 * Real.exp (I T) := by rw [hg_eq]
        _ = Real.exp (I T) := one_mul _
  · -- Part 2: Floquet eigenpair iteration & geometric decay (e049)
    intro M e1 e2 lam1 lam2 v1 v2 he1 he2 eta0
    have hpow : ∀ c : ℕ, (M ^ c).mulVec eta0 = (v1 * lam1 ^ c) • e1 + (v2 * lam2 ^ c) • e2 := by
      intro c
      induction c with
      | zero => simp [eta0]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, he1, he2, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> ring
    refine ⟨hpow, ?_⟩
    intro hl1 hl2 i
    have h1 : Filter.Tendsto (fun c : ℕ => (v1 * lam1 ^ c) * e1 i) Filter.atTop (nhds 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl1).const_mul v1
      simpa using ht.mul_const (e1 i)
    have h2 : Filter.Tendsto (fun c : ℕ => (v2 * lam2 ^ c) * e2 i) Filter.atTop (nhds 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl2).const_mul v2
      simpa using ht.mul_const (e2 i)
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr (fun c => ?_)
    rw [hpow c]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · -- Part 3: 2D Schur-Cohn / Jury Floquet stability criterion
    exact jury_2d_criterion
  · -- Part 4: Verbatim Erratum 2 audit of Eq. (9) (e050)
    have h0 : poincareTestFlow 0 = 1 / 2 := by
      simp [poincareTestFlow, Real.cos_zero, Real.sin_zero]
    have h2pi : poincareTestFlow (2 * Real.pi) = 1 / 2 := by
      simp [poincareTestFlow, Real.cos_two_pi, Real.sin_two_pi]
    have hd : ∀ t : ℝ, HasDerivAt poincareTestFlow (poincareTestF t (poincareTestFlow t)) t := by
      intro t
      have h := ((Real.hasDerivAt_cos t).fun_add (Real.hasDerivAt_sin t)).div_const 2
      exact h.congr_deriv (by simp only [poincareTestF, poincareTestFlow]; ring)
    have hint_exact :
        poincareTestFlow 0 + ∫ t in (0 : ℝ)..(2 * Real.pi), poincareTestF t (poincareTestFlow t) =
          poincareTestFlow (2 * Real.pi) := by
      have hcont : Continuous (fun t => poincareTestF t (poincareTestFlow t)) := by
        unfold poincareTestF poincareTestFlow; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hcont.intervalIntegrable 0 (2 * Real.pi))]
      ring
    have hint_frozen :
        poincareTestFlow 0 + ∫ t in (0 : ℝ)..(2 * Real.pi), poincareTestF 0 (poincareTestFlow t) =
          poincareTestFlow (2 * Real.pi) + 2 * Real.pi := by
      let G : ℝ → ℝ := fun t => t + (Real.cos t - Real.sin t) / 2
      have hG : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt G (poincareTestF 0 (poincareTestFlow t)) t := by
        intro t _
        have h := (hasDerivAt_id' t).fun_add
          (((Real.hasDerivAt_cos t).fun_sub (Real.hasDerivAt_sin t)).div_const 2)
        exact h.congr_deriv (by simp only [poincareTestF, poincareTestFlow, Real.cos_zero]; ring)
      have hcont : Continuous (fun t => poincareTestF 0 (poincareTestFlow t)) := by
        unfold poincareTestF poincareTestFlow; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (hcont.intervalIntegrable 0 (2 * Real.pi))]
      simp only [G, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, h0, h2pi]
      ring
    refine ⟨h0, h2pi, hd, hint_exact, hint_frozen, ?_⟩
    rw [hint_frozen]
    linarith [Real.pi_pos]
  · -- Part 5: Verbatim Erratum 2 audit of e052 vs e053
    have hM0 : monodromyTestM 0 = 1 := by
      simp [monodromyTestM, Real.sin_zero, Real.exp_zero]
    have hM2pi : monodromyTestM (2 * Real.pi) = Real.exp (-(2 * Real.pi)) := by
      simp [monodromyTestM, Real.sin_two_pi]
    have hden_pos : ∀ t : ℝ, 0 < 2 + Real.sin t := fun t => by linarith [Real.neg_one_le_sin t]
    have hd : ∀ t : ℝ, HasDerivAt monodromyTestM (monodromyTestA t * monodromyTestM t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).fun_neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => 2 + Real.sin s) (Real.cos t) t :=
        ((hasDerivAt_const t (2 : ℝ)).fun_add (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      refine ((h1.fun_mul h2).div_const 2).congr_deriv ?_
      simp only [monodromyTestA, monodromyTestM]
      have hne : 2 + Real.sin t ≠ 0 := ne_of_gt (hden_pos t)
      field_simp [hne]
    have hint_exact :
        1 + ∫ t in (0 : ℝ)..(2 * Real.pi), monodromyTestA t * monodromyTestM t =
          monodromyTestM (2 * Real.pi) := by
      have hcont : Continuous (fun t => monodromyTestA t * monodromyTestM t) := by
        unfold monodromyTestA monodromyTestM
        have hne : ∀ t : ℝ, 2 + Real.sin t ≠ 0 := fun t => ne_of_gt (hden_pos t)
        fun_prop (disch := assumption)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hcont.intervalIntegrable 0 (2 * Real.pi)), hM0]
      ring
    have hint_frozen :
        1 + ∫ t in (0 : ℝ)..(2 * Real.pi), monodromyTestA 0 * monodromyTestM t =
          3 / 8 + (5 / 8) * Real.exp (-(2 * Real.pi)) := by
      have ha0 : monodromyTestA 0 = -(1 / 2 : ℝ) := by
        simp [monodromyTestA, Real.cos_zero, Real.sin_zero]; norm_num
      let H : ℝ → ℝ := fun t => -Real.exp (-t) - Real.exp (-t) * (Real.sin t + Real.cos t) / 4
      have hH : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt H (monodromyTestM t) t := by
        intro t _
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).fun_neg).congr_deriv (by ring)
        have hsc : HasDerivAt (fun s : ℝ => Real.sin s + Real.cos s)
            (Real.cos t - Real.sin t) t :=
          ((Real.hasDerivAt_sin t).fun_add (Real.hasDerivAt_cos t)).congr_deriv (by ring)
        exact (hexp.fun_neg.fun_sub ((hexp.fun_mul hsc).div_const 4)).congr_deriv (by
          simp only [monodromyTestM]; ring)
      have hMcont : Continuous monodromyTestM := by unfold monodromyTestM; fun_prop
      have hI : ∫ t in (0 : ℝ)..(2 * Real.pi), monodromyTestM t =
          (5 / 4 : ℝ) * (1 - Real.exp (-(2 * Real.pi))) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH
          (hMcont.intervalIntegrable 0 (2 * Real.pi))]
        simp only [H, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero,
          neg_zero, Real.exp_zero]
        ring
      rw [intervalIntegral.integral_const_mul, ha0, hI]
      ring
    refine ⟨hM0, hM2pi, hd, hint_exact, hint_frozen, ?_⟩
    rw [hM2pi, hint_frozen]
    have hexp_lt : Real.exp (-(2 * Real.pi)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    linarith

/-! ## Theorem 3: Mean-field Gaussian gain, Stein's lemma, & Errata 3-4 (`e070`, `e073`) -/

private lemma hasDerivAt_errorFunc (u : ℝ) :
    HasDerivAt errorFunc ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u := by
  unfold errorFunc
  have hcont : Continuous (fun x : ℝ => Real.exp (-(x ^ 2))) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u)) hcont.continuousAt).const_mul
    (2 / Real.sqrt Real.pi)

private lemma hasDerivAt_scaledErf (x : ℝ) :
    HasDerivAt scaledErf (Real.exp (-(Real.pi / 4) * x ^ 2)) x := by
  unfold scaledErf
  have hlin : HasDerivAt (fun s : ℝ => Real.sqrt Real.pi / 2 * s) (Real.sqrt Real.pi / 2) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.sqrt Real.pi / 2)
  refine ((hasDerivAt_errorFunc _).comp x hlin).congr_deriv ?_
  have hsq : (Real.sqrt Real.pi / 2 * x) ^ 2 = (Real.pi / 4) * x ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
    ring
  have hne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [hsq]
  field_simp [hne]

private lemma abs_errorFunc_le_one (u : ℝ) : |errorFunc u| ≤ 1 := by
  unfold errorFunc
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hint_pos : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2)) = Real.sqrt Real.pi / 2 := by
    have h := integral_gaussian_Ioi (1 : ℝ)
    simpa [one_mul] using h
  have hle_half : |∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2))| ≤ Real.sqrt Real.pi / 2 := by
    have heven : ∀ v : ℝ, 0 ≤ v → ∫ x in (0 : ℝ)..v, Real.exp (-(x ^ 2)) ≤ Real.sqrt Real.pi / 2 := by
      intro v hv
      rw [← hint_pos, intervalIntegral.integral_of_le hv]
      have hsub : Set.Ioc (0 : ℝ) v ⊆ Set.Ioi (0 : ℝ) := fun x hx => hx.1
      have hintIoi : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-(x ^ 2)))
          (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
        have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        simpa [one_mul] using h.integrableOn
      exact MeasureTheory.setIntegral_mono_set hintIoi
        (Filter.Eventually.of_forall (fun x => le_of_lt (Real.exp_pos _)))
        (Filter.Eventually.of_forall hsub)
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hu (fun x _ => le_of_lt (Real.exp_pos _)))]
      exact heven u hu
    · have hswap : ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2)) =
          -(∫ x in (0 : ℝ)..(-u), Real.exp (-(x ^ 2))) := by
        have hcomp := intervalIntegral.integral_comp_neg (f := fun x : ℝ => Real.exp (-(x ^ 2)))
          (a := 0) (b := -u)
        simp only [neg_zero, neg_neg, neg_sq] at hcomp
        rw [intervalIntegral.integral_symm (a := 0) (b := u)] at hcomp
        linarith
      rw [hswap, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
            (fun x _ => le_of_lt (Real.exp_pos _)))]
      exact heven (-u) (by linarith)
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) hpi)]
  calc (2 / Real.sqrt Real.pi) * |∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2))|
      ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hle_half (le_of_lt (div_pos (by norm_num) hpi))
    _ = 1 := by field_simp [ne_of_gt hpi]

private lemma gaussian_gain_integral (Delta : ℝ) (hD : 0 ≤ Delta) :
    (1 / Real.sqrt (2 * Real.pi)) *
      ∫ z : ℝ, Real.exp (-(Real.pi * Delta / 4) * z ^ 2) * Real.exp (-(z ^ 2) / 2) =
      meanFieldGain Delta := by
  set b : ℝ := 1 / 2 + Real.pi * Delta / 4
  have hb : 0 < b := by positivity
  have hfn : (fun z : ℝ => Real.exp (-(Real.pi * Delta / 4) * z ^ 2) * Real.exp (-(z ^ 2) / 2)) =
      fun z : ℝ => Real.exp (-b * z ^ 2) := by
    funext z; rw [← Real.exp_add]; congr 1; simp only [b]; ring
  rw [hfn, integral_gaussian b]
  unfold meanFieldGain
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2b : 2 * b = 1 + Real.pi / 2 * Delta := by simp only [b]; ring
  rw [Real.sqrt_div (le_of_lt hpi), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2b : Real.sqrt 2 * Real.sqrt b = Real.sqrt (1 + Real.pi / 2 * Delta) := by
    rw [← Real.sqrt_mul (by norm_num), h2b]
  have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  have hsb : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [← hsqrt2b]
  field_simp [hsp, hsb, hs2]

theorem solution_mean_field_gaussian_gain_and_polar_subpopulations_audit :
    StatementMeanFieldGaussianGainAndPolarSubpopulationsAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: scaledErf, e064 Gaussian gain, monotonicity, limit, and Stein's lemma
    refine ⟨?_, hasDerivAt_scaledErf, hasDerivAt_errorFunc, ?_, ?_, ?_, ?_⟩
    · simp [scaledErf, errorFunc]
    · intro Delta hD
      refine ⟨gaussian_gain_integral Delta hD, ?_, ?_⟩
      · unfold meanFieldGain; positivity
      · unfold meanFieldGain
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + Real.pi / 2 * Delta) := by
          have hnn : 0 ≤ Real.pi / 2 * Delta := by positivity
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + Real.pi / 2 * Delta) := Real.sqrt_le_sqrt (by linarith)
        exact (div_le_one (lt_of_lt_of_le zero_lt_one h1)).mpr h1
    · intro D1 D2 hD1 hlt
      unfold meanFieldGain
      have hpos1 : 0 < 1 + Real.pi / 2 * D1 := by positivity
      have hlt' : 1 + Real.pi / 2 * D1 < 1 + Real.pi / 2 * D2 := by
        nlinarith [Real.pi_pos]
      exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hpos1)
        (Real.sqrt_lt_sqrt (le_of_lt hpos1) hlt')
    · -- meanFieldGain Delta → 0 as Delta → ∞
      unfold meanFieldGain
      have h1 : Filter.Tendsto (fun D : ℝ => 1 + Real.pi / 2 * D) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun D => by dsimp only [id]; linarith)
          (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < Real.pi / 2) Filter.tendsto_id)
      have h2 : Filter.Tendsto (fun D : ℝ => Real.sqrt (1 + Real.pi / 2 * D))
          Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp h1
      have h3 := tendsto_inv_atTop_zero.comp h2
      simpa [Function.comp_def, one_div] using h3
    · -- Exact Stein's lemma for scaledErf
      intro sig hsig
      let H : ℝ → ℝ := fun z => -Real.exp (-(z ^ 2) / 2) * scaledErf (sig * z)
      let f : ℝ → ℝ := fun z => z * scaledErf (sig * z) * Real.exp (-(z ^ 2) / 2)
      let g : ℝ → ℝ := fun z =>
        Real.exp (-(Real.pi * sig ^ 2 / 4) * z ^ 2) * Real.exp (-(z ^ 2) / 2)
      have hH : ∀ z : ℝ, HasDerivAt H (f z - sig * g z) z := by
        intro z
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2))
            (-z * Real.exp (-(z ^ 2) / 2)) z := by
          have hq : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-z) z :=
            ((hasDerivAt_pow 2 z).fun_neg.div_const 2).congr_deriv (by norm_num; ring)
          exact ((Real.hasDerivAt_exp _).comp z hq).congr_deriv (by ring)
        have herf : HasDerivAt (fun s : ℝ => scaledErf (sig * s))
            (Real.exp (-(Real.pi / 4) * (sig * z) ^ 2) * sig) z :=
          (hasDerivAt_scaledErf (sig * z)).comp z (by simpa using (hasDerivAt_id' z).const_mul sig)
        exact (hexp.fun_neg.fun_mul herf).congr_deriv (by
          simp only [f, g]
          have hsq : -(Real.pi / 4) * (sig * z) ^ 2 = -(Real.pi * sig ^ 2 / 4) * z ^ 2 := by ring
          rw [hsq]; ring)
      have hf_cont : Continuous f := by
        have herf_cont : Continuous scaledErf :=
          continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_scaledErf x).continuousAt)
        exact (continuous_id.mul (herf_cont.comp (continuous_const.mul continuous_id))).mul
          (by fun_prop)
      have hg_cont : Continuous g := by unfold g; fun_prop
      have hf_int : MeasureTheory.Integrable f MeasureTheory.volume := by
        refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mono'
          hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall (fun z => ?_))
        rw [Real.norm_eq_abs]
        simp only [f]
        have h1 : |scaledErf (sig * z)| ≤ 1 := abs_errorFunc_le_one _
        have h2 : |z| ≤ Real.exp (z ^ 2 / 4) := by
          have hsq : |z| ≤ z ^ 2 / 4 + 1 := by
            have := sq_nonneg (|z| - 2)
            rw [sub_sq, sq_abs] at this
            linarith
          exact le_trans hsq (by linarith [Real.add_one_le_exp (z ^ 2 / 4)])
        calc |z * scaledErf (sig * z) * Real.exp (-(z ^ 2) / 2)|
            = |z| * |scaledErf (sig * z)| * Real.exp (-(z ^ 2) / 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ |z| * 1 * Real.exp (-(z ^ 2) / 2) := by
              gcongr
          _ ≤ Real.exp (z ^ 2 / 4) * Real.exp (-(z ^ 2) / 2) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-(1 / 4 : ℝ) * z ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
      have hg_int : MeasureTheory.Integrable g MeasureTheory.volume := by
        have hfn : g = fun z => Real.exp (-(1 / 2 + Real.pi * sig ^ 2 / 4) * z ^ 2) := by
          funext z; simp only [g]; rw [← Real.exp_add]; congr 1; ring
        rw [hfn]
        exact integrable_exp_neg_mul_sq (by positivity)
      have hbdry : ∀ R : ℝ,
          ∫ z in (-R)..R, f z = H R - H (-R) + sig * ∫ z in (-R)..R, g z := by
        intro R
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z _ => hH z) ((hf_cont.sub (hg_cont.const_mul sig)).intervalIntegrable (-R) R)
        rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable (-R) R)
          ((hg_cont.const_mul sig).intervalIntegrable (-R) R),
          intervalIntegral.integral_const_mul] at hftc
        linarith
      have hH_zero : Filter.Tendsto (fun R : ℝ => H R - H (-R)) Filter.atTop (nhds 0) := by
        have hboundH : ∀ R : ℝ, |H R| ≤ Real.exp (-(R ^ 2) / 2) := fun R => by
          simp only [H, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (abs_errorFunc_le_one _)
        have hexp0 : Filter.Tendsto (fun R : ℝ => Real.exp (-(R ^ 2) / 2)) Filter.atTop (nhds 0) := by
          have hq : Filter.Tendsto (fun R : ℝ => -(R ^ 2) / 2) Filter.atTop Filter.atBot := by
            have h1 : Filter.Tendsto (fun R : ℝ => R ^ 2) Filter.atTop Filter.atTop :=
              Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
            have h2 : Filter.Tendsto (fun R : ℝ => -(1 / 2 : ℝ) * (R ^ 2))
                Filter.atTop Filter.atBot :=
              Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) h1
            exact h2.congr (fun R => by ring)
          exact Real.tendsto_exp_atBot.comp hq
        have hHR : Filter.Tendsto H Filter.atTop (nhds 0) :=
          squeeze_zero_norm (fun R => by simpa [Real.norm_eq_abs] using hboundH R) hexp0
        have hHnR : Filter.Tendsto (fun R => H (-R)) Filter.atTop (nhds 0) :=
          squeeze_zero_norm (fun R => by
            simpa [Real.norm_eq_abs, neg_sq] using hboundH (-R)) hexp0
        simpa using hHR.sub hHnR
      have hlhs : Filter.Tendsto (fun R : ℝ => ∫ z in (-R)..R, f z)
          Filter.atTop (nhds (∫ z : ℝ, f z)) :=
        MeasureTheory.intervalIntegral_tendsto_integral hf_int Filter.tendsto_neg_atTop_atBot
          Filter.tendsto_id
      have hrhs : Filter.Tendsto (fun R : ℝ => H R - H (-R) + sig * ∫ z in (-R)..R, g z)
          Filter.atTop (nhds (0 + sig * ∫ z : ℝ, g z)) :=
        hH_zero.add ((MeasureTheory.intervalIntegral_tendsto_integral hg_int
          Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).const_mul sig)
      have heq_int : ∫ z : ℝ, f z = sig * ∫ z : ℝ, g z := by
        have h1 := tendsto_nhds_unique hlhs (hrhs.congr (fun R => (hbdry R).symm))
        simpa using h1
      rw [heq_int, show (1 / Real.sqrt (2 * Real.pi)) * (sig * ∫ z : ℝ, g z) =
        sig * ((1 / Real.sqrt (2 * Real.pi)) * ∫ z : ℝ, g z) by ring,
        gaussian_gain_integral (sig ^ 2) (sq_nonneg sig)]
  · -- Part 2: Exact polar projection of finite-N Eq. (8) (e056)
    intro N tau alpha1 alpha2 r phi u n1 n2 x htau _hr k1 k2
    have hdot : k1 * dot n2 (fun j => Real.tanh (x j)) -
        k2 * dot n1 (fun j => Real.tanh (x j)) =
        dot (fun j => k1 * n2 j - k2 * n1 j) (fun j => Real.tanh (x j)) := by
      simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    simp only [kappaRHS]
    rw [mul_div_cancel₀ _ htau_ne, mul_div_cancel₀ _ htau_ne]
    have hlin : k1 * (-k2 + 1 / (N : ℝ) * dot n2 (fun j => Real.tanh (x j)) + alpha2 * u) -
        k2 * (-k1 + 1 / (N : ℝ) * dot n1 (fun j => Real.tanh (x j)) + alpha1 * u) =
        (1 / (N : ℝ)) * (k1 * dot n2 (fun j => Real.tanh (x j)) -
          k2 * dot n1 (fun j => Real.tanh (x j))) + (k1 * alpha2 - k2 * alpha1) * u := by ring
    rw [hlin, hdot]
    ring
  · -- Part 3: Exact polar projection of mean-field Eq. (10)
    intro s11 s12 s21 s22 sI1 sI2 r phi v Delta hr k1 k2 G dk1 dk2
    simp only [polarMeanFieldPop, k1, k2, G, dk1, dk2]
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp [hrne]
    ring
  · -- Part 4: Erratum 3 (e070 oscillator p1 sign flip)
    intro sDiag s_n1m2 r phi v Delta _hr hD
    have hGpos : 0 < meanFieldGain Delta := by unfold meanFieldGain; positivity
    have h1 : polarMeanFieldPop sDiag (-s_n1m2) s_n1m2 sDiag 0 0 r phi v Delta =
        p1PhaseVelExact s_n1m2 Delta := by
      simp only [polarMeanFieldPop, p1PhaseVelExact]
      have hsc := Real.cos_sq_add_sin_sq phi
      have htrig : -s_n1m2 * Real.cos phi ^ 2 - s_n1m2 * Real.sin phi ^ 2 = -s_n1m2 := by
        linear_combination -s_n1m2 * hsc
      have hinner :
          -s_n1m2 * Real.cos phi ^ 2 - s_n1m2 * Real.sin phi ^ 2 +
            (sDiag - sDiag) * Real.sin phi * Real.cos phi +
            v / r * (0 * Real.cos phi - 0 * Real.sin phi) = -s_n1m2 := by
        linarith
      rw [hinner]; ring
    refine ⟨h1, ?_, ?_⟩
    · simp only [p1PhaseVelPrintedE070, p1PhaseVelExact]; ring
    · intro hne heq
      simp only [p1PhaseVelPrintedE070, p1PhaseVelExact] at heq
      have hzero : 2 * s_n1m2 * meanFieldGain Delta = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact hne (by linarith)
      · exact (ne_of_gt hGpos) h
  · -- Part 5: Erratum 4 (e073 coupling p2, p3 missing pi & flipped signs)
    intro sDiag cRec gamma r phi v Delta hr hD
    have hGpos : 0 < meanFieldGain Delta := by unfold meanFieldGain; positivity
    have hsin_p2 : Real.sin (phi - 3 * Real.pi / 4) =
        -(Real.sqrt 2 / 2) * (Real.sin phi + Real.cos phi) := by
      have harg : phi - 3 * Real.pi / 4 = (phi + Real.pi / 4) - Real.pi := by ring
      rw [harg, Real.sin_sub_pi, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have hsin_p3 : Real.sin (phi + Real.pi / 4) =
        (Real.sqrt 2 / 2) * (Real.sin phi + Real.cos phi) := by
      rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have hcos2 : Real.cos (2 * phi) = (Real.cos phi) ^ 2 - (Real.sin phi) ^ 2 :=
      Real.cos_two_mul' phi
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hrne : r ≠ 0 := ne_of_gt hr
    have hp2 : polarMeanFieldPop sDiag cRec cRec sDiag gamma (-gamma) r phi v Delta =
        p2PhaseVelExact gamma cRec r phi v Delta := by
      simp only [polarMeanFieldPop, p2PhaseVelExact, hsin_p2, hcos2]
      have hinner :
          cRec * Real.cos phi ^ 2 - cRec * Real.sin phi ^ 2 +
            (sDiag - sDiag) * Real.sin phi * Real.cos phi +
            v / r * (-gamma * Real.cos phi - gamma * Real.sin phi) =
          Real.sqrt 2 / r * gamma * (-(Real.sqrt 2 / 2) * (Real.sin phi + Real.cos phi)) * v +
            cRec * (Real.cos phi ^ 2 - Real.sin phi ^ 2) := by
        field_simp [hrne]
        rw [Real.sq_sqrt (by norm_num)]
        ring
      rw [hinner]; ring
    have hp3 : polarMeanFieldPop sDiag cRec cRec sDiag (-gamma) gamma r phi v Delta =
        p3PhaseVelExact gamma cRec r phi v Delta := by
      simp only [polarMeanFieldPop, p3PhaseVelExact, hsin_p3, hcos2]
      have hinner :
          cRec * Real.cos phi ^ 2 - cRec * Real.sin phi ^ 2 +
            (sDiag - sDiag) * Real.sin phi * Real.cos phi +
            v / r * (gamma * Real.cos phi - -gamma * Real.sin phi) =
          Real.sqrt 2 / r * gamma * (Real.sqrt 2 / 2 * (Real.sin phi + Real.cos phi)) * v +
            cRec * (Real.cos phi ^ 2 - Real.sin phi ^ 2) := by
        field_simp [hrne]
        rw [Real.sq_sqrt (by norm_num)]
        ring
      rw [hinner]; ring
    have hsum_exact :
        p2PhaseVelExact gamma cRec r phi v Delta + p3PhaseVelExact gamma cRec r phi v Delta =
          2 * cRec * Real.cos (2 * phi) * meanFieldGain Delta := by
      simp only [p2PhaseVelExact, p3PhaseVelExact, hsin_p2, hsin_p3]
      ring
    have hsum_printed :
        p2PhaseVelPrintedE073 gamma cRec r phi v Delta +
          p3PhaseVelPrintedE073 gamma cRec r phi v Delta =
        (2 * Real.sqrt 2 / r * gamma * Real.cos (1 / 2) * Real.sin (phi - 1 / 4) * v +
          2 * cRec * Real.cos (2 * phi)) * meanFieldGain Delta := by
      have hss : Real.sin (phi + 1 / 4) + Real.sin (phi - 3 / 4) =
          2 * Real.sin (phi - 1 / 4) * Real.cos (1 / 2) := by
        have h := Real.sin_add_sin (phi + 1 / 4) (phi - 3 / 4)
        have h1 : (phi + 1 / 4 + (phi - 3 / 4)) / 2 = phi - 1 / 4 := by ring
        have h2 : (phi + 1 / 4 - (phi - 3 / 4)) / 2 = 1 / 2 := by ring
        rw [h1, h2] at h
        exact h
      simp only [p2PhaseVelPrintedE073, p3PhaseVelPrintedE073]
      have hcomb :
          (Real.sqrt 2 / r * gamma * Real.sin (phi + 1 / 4) * v + cRec * Real.cos (2 * phi)) +
          (Real.sqrt 2 / r * gamma * Real.sin (phi - 3 / 4) * v + cRec * Real.cos (2 * phi)) =
          Real.sqrt 2 / r * gamma * (Real.sin (phi + 1 / 4) + Real.sin (phi - 3 / 4)) * v +
            2 * cRec * Real.cos (2 * phi) := by ring
      calc (Real.sqrt 2 / r * gamma * Real.sin (phi + 1 / 4) * v + cRec * Real.cos (2 * phi)) *
              meanFieldGain Delta +
            (Real.sqrt 2 / r * gamma * Real.sin (phi - 3 / 4) * v + cRec * Real.cos (2 * phi)) *
              meanFieldGain Delta
          = ((Real.sqrt 2 / r * gamma * Real.sin (phi + 1 / 4) * v + cRec * Real.cos (2 * phi)) +
             (Real.sqrt 2 / r * gamma * Real.sin (phi - 3 / 4) * v + cRec * Real.cos (2 * phi))) *
              meanFieldGain Delta := by ring
        _ = (Real.sqrt 2 / r * gamma * (Real.sin (phi + 1 / 4) + Real.sin (phi - 3 / 4)) * v +
              2 * cRec * Real.cos (2 * phi)) * meanFieldGain Delta := by rw [hcomb]
        _ = (2 * Real.sqrt 2 / r * gamma * Real.cos (1 / 2) * Real.sin (phi - 1 / 4) * v +
              2 * cRec * Real.cos (2 * phi)) * meanFieldGain Delta := by rw [hss]; ring
    have hnum : (3 / 2 : ℝ) < Real.sin (Real.pi / 2 + 1 / 4) + Real.sin (Real.pi / 2 - 3 / 4) := by
      rw [Real.sin_add, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      have h1 := one_sub_sq_div_two_le_cos (1 / 4)
      have h2 := one_sub_sq_div_two_le_cos (3 / 4)
      norm_num at h1 h2
      linarith
    refine ⟨hp2, hp3, hsum_exact, hsum_printed, hnum, ?_, ?_⟩
    · intro hgam hv heq
      simp only [p2PhaseVelPrintedE073, p3PhaseVelPrintedE073] at heq
      have hfact :
          (Real.sqrt 2 / r * gamma * (Real.sin (Real.pi / 2 + 1 / 4) +
            Real.sin (Real.pi / 2 - 3 / 4)) * v) * meanFieldGain Delta = 0 := by linarith
      have h1 : Real.sqrt 2 / r ≠ 0 := div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) hrne
      have h2 : Real.sin (Real.pi / 2 + 1 / 4) + Real.sin (Real.pi / 2 - 3 / 4) ≠ 0 := by linarith
      have h3 : meanFieldGain Delta ≠ 0 := ne_of_gt hGpos
      have hprod_ne : (Real.sqrt 2 / r * gamma * (Real.sin (Real.pi / 2 + 1 / 4) +
          Real.sin (Real.pi / 2 - 3 / 4)) * v) * meanFieldGain Delta ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hgam) h2) hv) h3
      exact hprod_ne hfact
    · simp only [p2PhaseVelExact, hsin_p2, hsin_p3]
      ring

/-! ## Theorem 4: Coupled oscillators, harmonic averaging, saturation, & stimulus bifurcation -/

private lemma oscGain_continuous (d0 q : ℝ) (hd0 : 0 < d0) (hq : 0 ≤ q) :
    Continuous (oscGain d0 q) := by
  unfold oscGain
  have hpos : ∀ th : ℝ, 0 < d0 + q * (Real.sin th) ^ 2 := fun th => by positivity
  have hne : ∀ th : ℝ, Real.sqrt (d0 + q * (Real.sin th) ^ 2) ≠ 0 :=
    fun th => ne_of_gt (Real.sqrt_pos.mpr (hpos th))
  fun_prop (disch := assumption)

private lemma oscGain_add_pi (d0 q th : ℝ) :
    oscGain d0 q (th + Real.pi) = oscGain d0 q th := by
  simp [oscGain, Real.sin_add_pi]

private lemma oscGain_sub_from_pi (d0 q th : ℝ) :
    oscGain d0 q (Real.pi - th) = oscGain d0 q th := by
  simp [oscGain, Real.sin_pi_sub]

private lemma oscGain_sub_from_two_pi (d0 q th : ℝ) :
    oscGain d0 q (2 * Real.pi - th) = oscGain d0 q th := by
  simp [oscGain, Real.sin_two_pi_sub]

private lemma integral_sin_even_mul_oscGain (k : ℕ) (d0 q : ℝ) :
    ∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * (k : ℝ) * th) * oscGain d0 q th = 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun th : ℝ => Real.sin (2 * (k : ℝ) * th) * oscGain d0 q th)
    (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  simp only [sub_self, sub_zero] at hcomp
  have hneg : ∫ th in (0 : ℝ)..(2 * Real.pi),
      Real.sin (2 * (k : ℝ) * (2 * Real.pi - th)) * oscGain d0 q (2 * Real.pi - th) =
      -(∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * (k : ℝ) * th) * oscGain d0 q th) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun th _ => ?_)
    rw [oscGain_sub_from_two_pi]
    have harg : 2 * (k : ℝ) * (2 * Real.pi - th) =
        ((2 * k : ℕ) : ℝ) * (2 * Real.pi) - 2 * (k : ℝ) * th := by push_cast; ring
    have hsin : Real.sin (2 * (k : ℝ) * (2 * Real.pi - th)) = -Real.sin (2 * (k : ℝ) * th) := by
      rw [harg, Real.sin_sub, sin_nat_mul_two_pi, cos_nat_mul_two_pi]
      ring
    rw [hsin]; ring
  linarith

private lemma integral_cos_even_quarter (k : ℕ) (d0 q : ℝ) (hd0 : 0 < d0) (hq : 0 ≤ q) :
    ∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * (k : ℝ) * th) * oscGain d0 q th =
      4 * ∫ th in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (k : ℝ) * th) * oscGain d0 q th := by
  let f : ℝ → ℝ := fun th => Real.cos (2 * (k : ℝ) * th) * oscGain d0 q th
  have hf_cont : Continuous f :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (oscGain_continuous d0 q hd0 hq)
  have hper : ∀ th : ℝ, f (th + Real.pi) = f th := fun th => by
    simp only [f, oscGain_add_pi]
    have harg : 2 * (k : ℝ) * (th + Real.pi) = 2 * (k : ℝ) * th + (k : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have href : ∀ th : ℝ, f (Real.pi - th) = f th := fun th => by
    simp only [f, oscGain_sub_from_pi]
    have harg : 2 * (k : ℝ) * (Real.pi - th) = (k : ℕ) * (2 * Real.pi) - 2 * (k : ℝ) * th := by ring
    rw [harg, Real.cos_sub, cos_nat_mul_two_pi, sin_nat_mul_two_pi]
    ring
  have hsplit1 : ∫ th in (0 : ℝ)..(2 * Real.pi), f th =
      (∫ th in (0 : ℝ)..Real.pi, f th) + ∫ th in Real.pi..(2 * Real.pi), f th :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 Real.pi) (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift : ∫ th in Real.pi..(2 * Real.pi), f th = ∫ th in (0 : ℝ)..Real.pi, f th := by
    have h := intervalIntegral.integral_comp_add_right (f := f) (a := 0) (b := Real.pi) Real.pi
    simp only [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun th _ => hper th)
  have hsplit2 : ∫ th in (0 : ℝ)..Real.pi, f th =
      (∫ th in (0 : ℝ)..(Real.pi / 2), f th) + ∫ th in (Real.pi / 2)..Real.pi, f th :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (Real.pi / 2))
      (hf_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hfold : ∫ th in (Real.pi / 2)..Real.pi, f th = ∫ th in (0 : ℝ)..(Real.pi / 2), f th := by
    have h := intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := Real.pi / 2) Real.pi
    simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun th _ => href th)
  linarith

private lemma sym_inv_sqrt_strictMono {a x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) (hxa : x < a) :
    1 / Real.sqrt (a - y) + 1 / Real.sqrt (a + y) <
      1 / Real.sqrt (a - x) + 1 / Real.sqrt (a + x) := by
  let g : ℝ → ℝ := fun u => (Real.sqrt (a - u))⁻¹ + (Real.sqrt (a + u))⁻¹
  have hderiv : ∀ u ∈ Set.Icc y x,
      HasDerivAt g (1 / (2 * (a - u) * Real.sqrt (a - u)) -
        1 / (2 * (a + u) * Real.sqrt (a + u))) u := by
    intro u hu
    have h1pos : 0 < a - u := by linarith [hu.2]
    have h2pos : 0 < a + u := by linarith [hu.1]
    have hd1 : HasDerivAt (fun s => (Real.sqrt (a - s))⁻¹)
        (1 / (2 * (a - u) * Real.sqrt (a - u))) u := by
      have hs : HasDerivAt (fun s => Real.sqrt (a - s)) (-1 / (2 * Real.sqrt (a - u))) u := by
        have hsub : HasDerivAt (fun s => a - s) (-1) u :=
          ((hasDerivAt_const u a).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sqrt (ne_of_gt h1pos)).comp u hsub).congr_deriv (by ring)
      refine (hs.inv (ne_of_gt (Real.sqrt_pos.mpr h1pos))).congr_deriv ?_
      have hsq : Real.sqrt (a - u) ^ 2 = a - u := Real.sq_sqrt (le_of_lt h1pos)
      have hsne : Real.sqrt (a - u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1pos)
      field_simp [hsne, ne_of_gt h1pos]
      nlinarith [hsq]
    have hd2 : HasDerivAt (fun s => (Real.sqrt (a + s))⁻¹)
        (-(1 / (2 * (a + u) * Real.sqrt (a + u)))) u := by
      have hs : HasDerivAt (fun s => Real.sqrt (a + s)) (1 / (2 * Real.sqrt (a + u))) u := by
        have hadd : HasDerivAt (fun s => a + s) 1 u :=
          ((hasDerivAt_const u a).fun_add (hasDerivAt_id' u)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sqrt (ne_of_gt h2pos)).comp u hadd).congr_deriv (by ring)
      refine (hs.inv (ne_of_gt (Real.sqrt_pos.mpr h2pos))).congr_deriv ?_
      have hsq : Real.sqrt (a + u) ^ 2 = a + u := Real.sq_sqrt (le_of_lt h2pos)
      have hsne : Real.sqrt (a + u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pos)
      field_simp [hsne, ne_of_gt h2pos]
      nlinarith [hsq]
    exact (hd1.fun_add hd2).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Set.Icc y x) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hyx hg_cont
    (fun u hu => (hderiv u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
  rw [(hderiv c (Set.Ioo_subset_Icc_self hc)).deriv] at hslope
  have hc_pos : 0 < c := lt_of_le_of_lt hy0 hc.1
  have h1pos : 0 < a - c := by linarith [hc.2]
  have h2pos : 0 < a + c := by linarith
  have hlt_den : 2 * (a - c) * Real.sqrt (a - c) < 2 * (a + c) * Real.sqrt (a + c) := by
    have hlt1 : 2 * (a - c) < 2 * (a + c) := by linarith
    have hlt2 : Real.sqrt (a - c) < Real.sqrt (a + c) :=
      Real.sqrt_lt_sqrt (le_of_lt h1pos) (by linarith)
    exact mul_lt_mul hlt1 (le_of_lt hlt2) (Real.sqrt_pos.mpr h1pos) (by linarith)
  have hd_pos : 0 < 1 / (2 * (a - c) * Real.sqrt (a - c)) -
      1 / (2 * (a + c) * Real.sqrt (a + c)) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hlt_den)
  have hpos_slope : 0 < (g x - g y) / (x - y) := by linarith
  have hpos_diff := mul_pos hpos_slope (sub_pos.mpr hyx)
  rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hyx))] at hpos_diff
  simpa [g, one_div] using sub_pos.mp hpos_diff

private lemma oscFourierCos_one_pos (d0 q : ℝ) (hd0 : 0 < d0) (hq : 0 < q) :
    0 < oscFourierCos 1 d0 q := by
  unfold oscFourierCos
  rw [integral_cos_even_quarter 1 d0 q hd0 (le_of_lt hq)]
  simp only [Nat.cast_one, mul_one]
  apply mul_pos (by positivity)
  apply mul_pos (by norm_num)
  let f : ℝ → ℝ := fun th => Real.cos (2 * th) * oscGain d0 q th
  have hf_cont : Continuous f :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (oscGain_continuous d0 q hd0 (le_of_lt hq))
  have hsplit : ∫ th in (0 : ℝ)..(Real.pi / 2), f th =
      (∫ th in (0 : ℝ)..(Real.pi / 4), f th) + ∫ th in (Real.pi / 4)..(Real.pi / 2), f th :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (Real.pi / 4))
      (hf_cont.intervalIntegrable (Real.pi / 4) (Real.pi / 2))).symm
  have hfold : ∫ th in (Real.pi / 4)..(Real.pi / 2), f th =
      -(∫ th in (0 : ℝ)..(Real.pi / 4), Real.cos (2 * th) * oscGain d0 q (Real.pi / 2 - th)) := by
    have h := intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := Real.pi / 4)
      (Real.pi / 2)
    simp only [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun th _ => ?_)
    simp only [f]
    rw [show 2 * (Real.pi / 2 - th) = Real.pi - 2 * th by ring, Real.cos_pi_sub]
    ring
  have hcont2 : Continuous (fun th : ℝ => Real.cos (2 * th) * oscGain d0 q (Real.pi / 2 - th)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((oscGain_continuous d0 q hd0 (le_of_lt hq)).comp (continuous_const.sub continuous_id))
  change 0 < ∫ th in (0 : ℝ)..(Real.pi / 2), f th
  rw [hsplit, hfold, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 (Real.pi / 4))
        (hcont2.intervalIntegrable 0 (Real.pi / 4))]
  let h : ℝ → ℝ := fun th => Real.cos (2 * th) * (oscGain d0 q th - oscGain d0 q (Real.pi / 2 - th))
  have hcongr : ∫ th in (0 : ℝ)..(Real.pi / 4),
      (f th - Real.cos (2 * th) * oscGain d0 q (Real.pi / 2 - th)) =
      ∫ th in (0 : ℝ)..(Real.pi / 4), h th :=
    intervalIntegral.integral_congr (fun th _ => by simp only [f, h]; ring)
  rw [hcongr]
  have hh_cont : ContinuousOn h (Set.Icc 0 (Real.pi / 4)) := by
    have h1 : Continuous (fun th => oscGain d0 q (Real.pi / 2 - th)) :=
      (oscGain_continuous d0 q hd0 (le_of_lt hq)).comp (continuous_const.sub continuous_id)
    exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((oscGain_continuous d0 q hd0 (le_of_lt hq)).sub h1)).continuousOn
  have hh_nn : ∀ th ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 ≤ h th := by
    intro th ⟨h0, h4⟩
    have hc : 0 ≤ Real.cos (2 * th) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hdiff : 0 ≤ oscGain d0 q th - oscGain d0 q (Real.pi / 2 - th) := by
      simp only [oscGain, Real.sin_pi_div_two_sub]
      have hsq : (Real.sin th) ^ 2 ≤ (Real.cos th) ^ 2 := by
        have h2 := Real.cos_two_mul' th
        linarith
      have hden : d0 + q * (Real.sin th) ^ 2 ≤ d0 + q * (Real.cos th) ^ 2 := by nlinarith
      have hpos : 0 < Real.sqrt (d0 + q * (Real.sin th) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos (Real.sqrt_le_sqrt hden))
    exact mul_nonneg hc hdiff
  have hh_pos : 0 < h (Real.pi / 8) := by
    simp only [h, oscGain, Real.sin_pi_div_two_sub]
    have hc : 0 < Real.cos (2 * (Real.pi / 8)) := by
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]; positivity
    have hsq : (Real.sin (Real.pi / 8)) ^ 2 < (Real.cos (Real.pi / 8)) ^ 2 := by
      have h2 := Real.cos_two_mul' (Real.pi / 8)
      linarith
    have hden : d0 + q * (Real.sin (Real.pi / 8)) ^ 2 < d0 + q * (Real.cos (Real.pi / 8)) ^ 2 := by
      nlinarith
    have hpos : 0 < Real.sqrt (d0 + q * (Real.sin (Real.pi / 8)) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    exact mul_pos hc (sub_pos.mpr (one_div_lt_one_div_of_lt hpos
      (Real.sqrt_lt_sqrt (by positivity) hden)))
  exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hh_cont
    (fun th hth => hh_nn th (Set.Ioc_subset_Icc_self hth))
    ⟨Real.pi / 8, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hh_pos⟩

private lemma oscFourierCos_two_pos (d0 q : ℝ) (hd0 : 0 < d0) (hq : 0 < q) :
    0 < oscFourierCos 2 d0 q := by
  unfold oscFourierCos
  rw [integral_cos_even_quarter 2 d0 q hd0 (le_of_lt hq)]
  apply mul_pos (by positivity)
  apply mul_pos (by norm_num)
  let f : ℝ → ℝ := fun th => Real.cos (4 * th) * oscGain d0 q th
  have hf_cont : Continuous f :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (oscGain_continuous d0 q hd0 (le_of_lt hq))
  have hcast4 : ∫ th in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * ((2 : ℕ) : ℝ) * th) * oscGain d0 q th =
      ∫ th in (0 : ℝ)..(Real.pi / 2), f th :=
    intervalIntegral.integral_congr (fun th _ => by
      simp only [f]; congr 2; push_cast; ring)
  rw [hcast4]
  have hsplit : ∫ th in (0 : ℝ)..(Real.pi / 2), f th =
      (∫ th in (0 : ℝ)..(Real.pi / 4), f th) + ∫ th in (Real.pi / 4)..(Real.pi / 2), f th :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (Real.pi / 4))
      (hf_cont.intervalIntegrable (Real.pi / 4) (Real.pi / 2))).symm
  have hfold1 : ∫ th in (Real.pi / 4)..(Real.pi / 2), f th =
      ∫ th in (0 : ℝ)..(Real.pi / 4), Real.cos (4 * th) * oscGain d0 q (Real.pi / 2 - th) := by
    have h := intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := Real.pi / 4)
      (Real.pi / 2)
    simp only [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr (fun th _ => ?_)
    simp only [f]
    rw [show 4 * (Real.pi / 2 - th) = 2 * Real.pi - 4 * th by ring, Real.cos_two_pi_sub]
  have hH_eq : ∀ th : ℝ, oscGain d0 q th + oscGain d0 q (Real.pi / 2 - th) = orthSatSum d0 q th := by
    intro th
    simp only [oscGain, orthSatSum, Real.sin_pi_div_two_sub]
    ring
  have hcont_shift : Continuous (fun th : ℝ => Real.cos (4 * th) * oscGain d0 q (Real.pi / 2 - th)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((oscGain_continuous d0 q hd0 (le_of_lt hq)).comp (continuous_const.sub continuous_id))
  have hsum : ∫ th in (0 : ℝ)..(Real.pi / 2), f th =
      ∫ th in (0 : ℝ)..(Real.pi / 4), Real.cos (4 * th) * orthSatSum d0 q th := by
    rw [hsplit, hfold1, ← intervalIntegral.integral_add
      (hf_cont.intervalIntegrable 0 (Real.pi / 4))
      (hcont_shift.intervalIntegrable 0 (Real.pi / 4))]
    refine intervalIntegral.integral_congr (fun th _ => ?_)
    simp only [f, ← hH_eq]; ring
  rw [hsum]
  let F : ℝ → ℝ := fun th => Real.cos (4 * th) * orthSatSum d0 q th
  have hH_cont : Continuous (orthSatSum d0 q) := by
    have h1 : Continuous (fun th => oscGain d0 q th + oscGain d0 q (Real.pi / 2 - th)) :=
      (oscGain_continuous d0 q hd0 (le_of_lt hq)).add
        ((oscGain_continuous d0 q hd0 (le_of_lt hq)).comp (continuous_const.sub continuous_id))
    simpa [hH_eq] using h1
  have hF_cont : Continuous F :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hH_cont
  have hsplit2 : ∫ th in (0 : ℝ)..(Real.pi / 4), F th =
      (∫ th in (0 : ℝ)..(Real.pi / 8), F th) + ∫ th in (Real.pi / 8)..(Real.pi / 4), F th :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 (Real.pi / 8))
      (hF_cont.intervalIntegrable (Real.pi / 8) (Real.pi / 4))).symm
  have hfold2 : ∫ th in (Real.pi / 8)..(Real.pi / 4), F th =
      -(∫ th in (0 : ℝ)..(Real.pi / 8), Real.cos (4 * th) * orthSatSum d0 q (Real.pi / 4 - th)) := by
    have h := intervalIntegral.integral_comp_sub_left (f := F) (a := 0) (b := Real.pi / 8)
      (Real.pi / 4)
    simp only [sub_zero, show Real.pi / 4 - Real.pi / 8 = Real.pi / 8 by ring] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun th _ => ?_)
    simp only [F]
    rw [show 4 * (Real.pi / 4 - th) = Real.pi - 4 * th by ring, Real.cos_pi_sub]
    ring
  have hcontF2 : Continuous (fun th : ℝ => Real.cos (4 * th) * orthSatSum d0 q (Real.pi / 4 - th)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (hH_cont.comp (continuous_const.sub continuous_id))
  change 0 < ∫ th in (0 : ℝ)..(Real.pi / 4), F th
  rw [hsplit2, hfold2, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub (hF_cont.intervalIntegrable 0 (Real.pi / 8))
        (hcontF2.intervalIntegrable 0 (Real.pi / 8))]
  let h : ℝ → ℝ := fun th => Real.cos (4 * th) * (orthSatSum d0 q th - orthSatSum d0 q (Real.pi / 4 - th))
  have hcongr : ∫ th in (0 : ℝ)..(Real.pi / 8),
      (F th - Real.cos (4 * th) * orthSatSum d0 q (Real.pi / 4 - th)) =
      ∫ th in (0 : ℝ)..(Real.pi / 8), h th :=
    intervalIntegral.integral_congr (fun th _ => by simp only [F, h]; ring)
  rw [hcongr]
  have hH_sym : ∀ th : ℝ,
      orthSatSum d0 q th =
        1 / Real.sqrt ((d0 + q / 2) - (q / 2) * Real.cos (2 * th)) +
        1 / Real.sqrt ((d0 + q / 2) + (q / 2) * Real.cos (2 * th)) := by
    intro th
    unfold orthSatSum
    have hc2 : (Real.cos th) ^ 2 = (1 + Real.cos (2 * th)) / 2 := by
      rw [Real.cos_two_mul]; ring
    have hs2 : (Real.sin th) ^ 2 = (1 - Real.cos (2 * th)) / 2 := by
      rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq th]
    rw [hc2, hs2]
    have h1 : d0 + q * ((1 + Real.cos (2 * th)) / 2) = (d0 + q / 2) + (q / 2) * Real.cos (2 * th) := by ring
    have h2 : d0 + q * ((1 - Real.cos (2 * th)) / 2) = (d0 + q / 2) - (q / 2) * Real.cos (2 * th) := by ring
    rw [h1, h2]; ring
  have hH_shift : ∀ th : ℝ,
      orthSatSum d0 q (Real.pi / 4 - th) =
        1 / Real.sqrt ((d0 + q / 2) - (q / 2) * Real.sin (2 * th)) +
        1 / Real.sqrt ((d0 + q / 2) + (q / 2) * Real.sin (2 * th)) := by
    intro th
    rw [hH_sym, show 2 * (Real.pi / 4 - th) = Real.pi / 2 - 2 * th by ring,
        Real.cos_pi_div_two_sub]
  have hh_cont : ContinuousOn h (Set.Icc 0 (Real.pi / 8)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (hH_cont.sub (hH_cont.comp (continuous_const.sub continuous_id)))).continuousOn
  have hh_pos_on : ∀ th ∈ Set.Ioo (0 : ℝ) (Real.pi / 8), 0 < h th := by
    intro th ⟨h0, h8⟩
    have hc4 : 0 < Real.cos (4 * th) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hs_nn : 0 ≤ Real.sin (2 * th) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcs_lt : Real.sin (2 * th) < Real.cos (2 * th) := by
      have hsq : (Real.sin (2 * th)) ^ 2 < (Real.cos (2 * th)) ^ 2 := by
        have h2 := Real.cos_two_mul' (2 * th)
        rw [show 2 * (2 * th) = 4 * th by ring] at h2
        linarith
      have hc2_pos : 0 < Real.cos (2 * th) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      nlinarith
    have hxa : (q / 2) * Real.cos (2 * th) < d0 + q / 2 := by
      have := Real.cos_le_one (2 * th)
      nlinarith
    have hdiff := sym_inv_sqrt_strictMono (a := d0 + q / 2)
      (mul_nonneg (by linarith) hs_nn) (mul_lt_mul_of_pos_left hcs_lt (by linarith)) hxa
    simp only [h]
    rw [hH_sym th, hH_shift th]
    exact mul_pos hc4 (sub_pos.mpr hdiff)
  have hh_nn : ∀ th ∈ Set.Icc (0 : ℝ) (Real.pi / 8), 0 ≤ h th := by
    intro th ⟨h0, h8⟩
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · simp only [h, mul_zero, Real.cos_zero, one_mul]
      rw [hH_sym 0, hH_shift 0, mul_zero, Real.cos_zero, Real.sin_zero]
      have hlt := sym_inv_sqrt_strictMono (a := d0 + q / 2) (x := q / 2) (y := 0) (le_refl 0)
        (by linarith) (by linarith)
      simpa using le_of_lt (sub_pos.mpr hlt)
    · rcases eq_or_lt_of_le h8 with rfl | h8'
      · simp only [h]
        rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_mul]
      · exact le_of_lt (hh_pos_on th ⟨h0', h8'⟩)
  exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hh_cont
    (fun th hth => hh_nn th (Set.Ioc_subset_Icc_self hth))
    ⟨Real.pi / 16, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      hh_pos_on (Real.pi / 16) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

private lemma oscFourierCos_one_sat_bound (d0 q : ℝ) (hd0 : 0 < d0) (hq : 0 < q) :
    oscFourierCos 1 d0 q ≤ 3 / Real.sqrt (Real.sqrt (d0 * q)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcontG := oscGain_continuous d0 q hd0 (le_of_lt hq)
  have hstep1 : oscFourierCos 1 d0 q ≤
      (2 / Real.pi) * ∫ th in (0 : ℝ)..(Real.pi / 2), oscGain d0 q th := by
    unfold oscFourierCos
    rw [integral_cos_even_quarter 1 d0 q hd0 (le_of_lt hq)]
    simp only [Nat.cast_one, mul_one]
    have hcoeff : 1 / (2 * Real.pi) * (4 * ∫ th in (0 : ℝ)..(Real.pi / 2),
        Real.cos (2 * th) * oscGain d0 q th) =
        (2 / Real.pi) * ∫ th in (0 : ℝ)..(Real.pi / 2),
          Real.cos (2 * th) * oscGain d0 q th := by field_simp [ne_of_gt hpi]; ring
    rw [hcoeff]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_on (by linarith)
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcontG).intervalIntegrable
        0 (Real.pi / 2))
      (hcontG.intervalIntegrable 0 (Real.pi / 2))
    intro th _
    have hGnn : 0 ≤ oscGain d0 q th := by unfold oscGain; positivity
    exact mul_le_of_le_one_left hGnn (Real.cos_le_one _)
  rcases le_or_gt q d0 with hqd | hdq
  · -- Case q ≤ d0: bounded by 1 / sqrt d0 ≤ 3 / (d0*q)^(1/4)
    have hInt : ∫ th in (0 : ℝ)..(Real.pi / 2), oscGain d0 q th ≤ (Real.pi / 2) * (1 / Real.sqrt d0) := by
      have hconst := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
        (hcontG.intervalIntegrable 0 (Real.pi / 2))
        (intervalIntegrable_const (c := 1 / Real.sqrt d0))
        (fun th _ => by
          unfold oscGain
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd0)
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin th)])))
      simpa [intervalIntegral.integral_const] using hconst
    have h1 : oscFourierCos 1 d0 q ≤ 1 / Real.sqrt d0 := by
      calc oscFourierCos 1 d0 q
          ≤ (2 / Real.pi) * ((Real.pi / 2) * (1 / Real.sqrt d0)) :=
            le_trans hstep1 (mul_le_mul_of_nonneg_left hInt (by positivity))
        _ = 1 / Real.sqrt d0 := by field_simp [ne_of_gt hpi]
    have h2 : Real.sqrt (Real.sqrt (d0 * q)) ≤ Real.sqrt d0 := by
      have hsq : Real.sqrt (d0 * q) ≤ d0 := by
        rw [Real.sqrt_le_left (le_of_lt hd0)]
        nlinarith
      exact Real.sqrt_le_sqrt hsq
    have h3 : 1 / Real.sqrt d0 ≤ 1 / Real.sqrt (Real.sqrt (d0 * q)) :=
      one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / Real.sqrt (Real.sqrt (d0 * q)) ≤ 3 / Real.sqrt (Real.sqrt (d0 * q)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · -- Case d0 < q: split at eta = (d0 / q)^(1/4) ∈ (0, 1) ⊂ (0, pi/2)
    set eta := Real.sqrt (Real.sqrt (d0 / q))
    have heta_pos : 0 < eta := by positivity
    have heta_lt_one : eta < 1 := by
      have h1 : d0 / q < 1 := (div_lt_one hq).mpr hdq
      have h2 : Real.sqrt (d0 / q) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using h1
      rw [Real.sqrt_lt' zero_lt_one]; simpa using h2
    have heta_lt_pi2 : eta < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hsplit : ∫ th in (0 : ℝ)..(Real.pi / 2), oscGain d0 q th =
        (∫ th in (0 : ℝ)..eta, oscGain d0 q th) + ∫ th in eta..(Real.pi / 2), oscGain d0 q th :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontG.intervalIntegrable 0 eta) (hcontG.intervalIntegrable eta (Real.pi / 2))).symm
    have hpart1 : ∫ th in (0 : ℝ)..eta, oscGain d0 q th ≤ eta / Real.sqrt d0 := by
      have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt heta_pos)
        (hcontG.intervalIntegrable 0 eta)
        (intervalIntegrable_const (c := 1 / Real.sqrt d0))
        (fun th _ => by
          unfold oscGain
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd0)
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin th)])))
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      linarith [show eta * (1 / Real.sqrt d0) = eta / Real.sqrt d0 by ring]
    have hpart2 : ∫ th in eta..(Real.pi / 2), oscGain d0 q th ≤
        Real.pi ^ 2 / (4 * eta * Real.sqrt q) := by
      have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt heta_lt_pi2)
        (hcontG.intervalIntegrable eta (Real.pi / 2))
        (intervalIntegrable_const (c := Real.pi / (2 * eta * Real.sqrt q)))
        (fun th hth => by
          unfold oscGain
          have hsin : (2 / Real.pi) * eta ≤ Real.sin th :=
            le_trans (mul_le_mul_of_nonneg_left hth.1 (by positivity))
              (jordan_sin_ge th (le_trans (le_of_lt heta_pos) hth.1) hth.2)
          have hsq : ((2 / Real.pi) * eta) ^ 2 * q ≤ d0 + q * (Real.sin th) ^ 2 := by
            have h1 : ((2 / Real.pi) * eta) ^ 2 ≤ (Real.sin th) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hsin 2
            nlinarith
          have hrt : (2 / Real.pi) * eta * Real.sqrt q ≤ Real.sqrt (d0 + q * (Real.sin th) ^ 2) := by
            have hL : (2 / Real.pi) * eta * Real.sqrt q =
                Real.sqrt (((2 / Real.pi) * eta) ^ 2 * q) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            rw [hL]
            exact Real.sqrt_le_sqrt hsq
          have hinv := one_div_le_one_div_of_le (by positivity) hrt
          have heq : 1 / ((2 / Real.pi) * eta * Real.sqrt q) =
              Real.pi / (2 * eta * Real.sqrt q) := by
            field_simp [ne_of_gt hpi, ne_of_gt heta_pos, ne_of_gt (Real.sqrt_pos.mpr hq)]
          linarith)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      have hsub : Real.pi / 2 - eta ≤ Real.pi / 2 := by linarith
      calc ∫ th in eta..(Real.pi / 2), oscGain d0 q th
          ≤ (Real.pi / 2 - eta) * (Real.pi / (2 * eta * Real.sqrt q)) := h
        _ ≤ (Real.pi / 2) * (Real.pi / (2 * eta * Real.sqrt q)) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = Real.pi ^ 2 / (4 * eta * Real.sqrt q) := by ring
    have hprod_id : eta / Real.sqrt d0 = 1 / Real.sqrt (Real.sqrt (d0 * q)) := by
      have h1 : eta ^ 2 = Real.sqrt (d0 / q) := Real.sq_sqrt (by positivity)
      have h2 : (eta / Real.sqrt d0) ^ 2 = 1 / Real.sqrt (d0 * q) := by
        rw [div_pow, h1, Real.sq_sqrt (le_of_lt hd0), Real.sqrt_div (le_of_lt hd0),
            Real.sqrt_mul (le_of_lt hd0)]
        have hsd : Real.sqrt d0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd0)
        have hsq' : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
        have hdsq : Real.sqrt d0 * Real.sqrt d0 = d0 := Real.mul_self_sqrt (le_of_lt hd0)
        field_simp [hsd, hsq', ne_of_gt hd0]
        nlinarith [hdsq]
      have h3 : (1 / Real.sqrt (Real.sqrt (d0 * q))) ^ 2 = 1 / Real.sqrt (d0 * q) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      nlinarith [div_nonneg (le_of_lt heta_pos) (Real.sqrt_nonneg d0),
        show (0 : ℝ) ≤ 1 / Real.sqrt (Real.sqrt (d0 * q)) by positivity]
    have hprod_id2 : 1 / (eta * Real.sqrt q) = 1 / Real.sqrt (Real.sqrt (d0 * q)) := by
      have h1 : eta ^ 2 = Real.sqrt (d0 / q) := Real.sq_sqrt (by positivity)
      have h2 : (eta * Real.sqrt q) ^ 2 = Real.sqrt (d0 * q) := by
        rw [mul_pow, h1, Real.sq_sqrt (le_of_lt hq), Real.sqrt_div (le_of_lt hd0),
            Real.sqrt_mul (le_of_lt hd0)]
        have hsq' : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
        have hqsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (le_of_lt hq)
        field_simp [hsq']
        nlinarith [hqsq]
      have h3 : eta * Real.sqrt q = Real.sqrt (Real.sqrt (d0 * q)) := by
        rw [← h2, Real.sqrt_sq (by positivity)]
      rw [h3]
    have hcomb : (2 / Real.pi) * (eta / Real.sqrt d0 + Real.pi ^ 2 / (4 * eta * Real.sqrt q)) =
        (2 / Real.pi + Real.pi / 2) * (1 / Real.sqrt (Real.sqrt (d0 * q))) := by
      have hterm2 : (2 / Real.pi) * (Real.pi ^ 2 / (4 * eta * Real.sqrt q)) =
          (Real.pi / 2) * (1 / (eta * Real.sqrt q)) := by
        field_simp [ne_of_gt hpi, ne_of_gt heta_pos, ne_of_gt (Real.sqrt_pos.mpr hq)]; ring
      rw [mul_add, hterm2, hprod_id, hprod_id2]
      ring
    have hconst_lt : 2 / Real.pi + Real.pi / 2 ≤ 3 := by
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have h1 : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
      linarith
    calc oscFourierCos 1 d0 q
        ≤ (2 / Real.pi) * (eta / Real.sqrt d0 + Real.pi ^ 2 / (4 * eta * Real.sqrt q)) := by
          refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [hsplit]; linarith
      _ = (2 / Real.pi + Real.pi / 2) * (1 / Real.sqrt (Real.sqrt (d0 * q))) := hcomb
      _ ≤ 3 * (1 / Real.sqrt (Real.sqrt (d0 * q))) :=
          mul_le_mul_of_nonneg_right hconst_lt (by positivity)
      _ = 3 / Real.sqrt (Real.sqrt (d0 * q)) := by ring

private lemma adler_M_harmonic_complete (M : ℕ) (dOmega KM : ℝ)
    (hM : 0 < M) (hKM : 0 < KM) (hdet : |dOmega| < KM) :
    let alpha := Real.arccos (-dOmega / KM)
    let st : Fin M → ℝ := fun j => (alpha + 2 * Real.pi * (j : ℝ)) / (M : ℝ)
    let un : Fin M → ℝ := fun j => (2 * Real.pi - alpha + 2 * Real.pi * (j : ℝ)) / (M : ℝ)
    (∀ j : Fin M,
      0 < st j ∧ st j < un j ∧ un j < 2 * Real.pi ∧
      adlerHarmonic M dOmega KM (st j) = 0 ∧
      adlerHarmonic M dOmega KM (un j) = 0 ∧
      HasDerivAt (adlerHarmonic M dOmega KM)
        (-(M : ℝ) * Real.sqrt (KM ^ 2 - dOmega ^ 2)) (st j) ∧
      HasDerivAt (adlerHarmonic M dOmega KM)
        ((M : ℝ) * Real.sqrt (KM ^ 2 - dOmega ^ 2)) (un j)) ∧
    Function.Injective st ∧ Function.Injective un ∧
    (∀ delta : ℝ, 0 ≤ delta → delta < 2 * Real.pi →
      adlerHarmonic M dOmega KM delta = 0 →
      ∃ j : Fin M, delta = st j ∨ delta = un j) := by
  intro alpha st un
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hratio_gt : -1 < -dOmega / KM := by
    rw [lt_div_iff₀ hKM]; linarith [(abs_lt.mp hdet).2]
  have hratio_lt : -dOmega / KM < 1 := by
    rw [div_lt_iff₀ hKM]; linarith [(abs_lt.mp hdet).1]
  have halpha_pos : 0 < alpha := by
    unfold alpha
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (le_of_lt hratio_gt) hratio_lt (le_refl 1)
  have halpha_lt : alpha < Real.pi := by
    unfold alpha
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (le_refl (-1)) hratio_gt (le_of_lt hratio_lt)
  have hcos_a : Real.cos alpha = -dOmega / KM :=
    Real.cos_arccos (le_of_lt hratio_gt) (le_of_lt hratio_lt)
  have hsin_a : Real.sin alpha = Real.sqrt (KM ^ 2 - dOmega ^ 2) / KM := by
    rw [Real.sin_arccos]
    have h1 : 1 - (-dOmega / KM) ^ 2 = (KM ^ 2 - dOmega ^ 2) / KM ^ 2 := by
      field_simp [ne_of_gt hKM]
    rw [h1, Real.sqrt_div (by nlinarith [(abs_lt.mp hdet).1, (abs_lt.mp hdet).2]),
        Real.sqrt_sq (le_of_lt hKM)]
  have hderiv_gen : ∀ delta : ℝ,
      HasDerivAt (adlerHarmonic M dOmega KM) (-(M : ℝ) * KM * Real.sin ((M : ℝ) * delta)) delta := by
    intro delta
    unfold adlerHarmonic
    have hlin : HasDerivAt (fun x : ℝ => (M : ℝ) * x) (M : ℝ) delta := by
      simpa using (hasDerivAt_id' delta).const_mul (M : ℝ)
    have h1 := ((Real.hasDerivAt_cos ((M : ℝ) * delta)).comp delta hlin).const_mul KM
    exact ((hasDerivAt_const delta dOmega).fun_add h1).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hj_lt : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
    have hMst : (M : ℝ) * st j = alpha + (j : ℕ) * (2 * Real.pi) := by
      simp only [st]; field_simp [hMne]
    have hMun : (M : ℝ) * un j = ((j : ℕ) + 1 : ℕ) * (2 * Real.pi) - alpha := by
      simp only [un]; push_cast; field_simp [hMne]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (by nlinarith [Real.pi_pos]) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · rw [div_lt_iff₀ hMpos]
      nlinarith [Real.pi_pos]
    · unfold adlerHarmonic
      rw [hMst, Real.cos_add_nat_mul_two_pi, hcos_a]
      field_simp [ne_of_gt hKM]; ring
    · unfold adlerHarmonic
      rw [hMun, Real.cos_sub, cos_nat_mul_two_pi, sin_nat_mul_two_pi, hcos_a]
      field_simp [ne_of_gt hKM]; ring
    · refine (hderiv_gen (st j)).congr_deriv ?_
      rw [hMst, Real.sin_add_nat_mul_two_pi, hsin_a]
      field_simp [ne_of_gt hKM]
    · refine (hderiv_gen (un j)).congr_deriv ?_
      rw [hMun, Real.sin_sub, sin_nat_mul_two_pi, cos_nat_mul_two_pi, hsin_a]
      field_simp [ne_of_gt hKM]; ring
  · intro j1 j2 heq
    simp only [st] at heq
    have h1 : (j1 : ℝ) = (j2 : ℝ) := by
      have hmul := congr_arg (fun z => z * (M : ℝ)) heq
      rw [div_mul_cancel₀ _ hMne, div_mul_cancel₀ _ hMne] at hmul
      nlinarith [Real.pi_pos]
    exact Fin.ext (Nat.cast_injective h1)
  · intro j1 j2 heq
    simp only [un] at heq
    have h1 : (j1 : ℝ) = (j2 : ℝ) := by
      have hmul := congr_arg (fun z => z * (M : ℝ)) heq
      rw [div_mul_cancel₀ _ hMne, div_mul_cancel₀ _ hMne] at hmul
      nlinarith [Real.pi_pos]
    exact Fin.ext (Nat.cast_injective h1)
  · intro delta h0 h2pi hzero
    unfold adlerHarmonic at hzero
    have hcos_eq : Real.cos ((M : ℝ) * delta) = Real.cos alpha := by
      rw [hcos_a]
      have : KM * Real.cos ((M : ℝ) * delta) = -dOmega := by linarith
      rw [← this]; field_simp [ne_of_gt hKM]
    rw [Real.cos_eq_cos_iff] at hcos_eq
    have hMdelta_nn : 0 ≤ (M : ℝ) * delta := mul_nonneg (le_of_lt hMpos) h0
    have hMdelta_lt : (M : ℝ) * delta < (M : ℝ) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_left h2pi hMpos
    rcases hcos_eq with ⟨k, hk | hk⟩
    · -- alpha = 2 * k * pi + M * delta => M * delta = alpha + 2 * (-k) * pi
      set m : ℤ := -k
      have hmd : (M : ℝ) * delta = alpha + 2 * Real.pi * (m : ℝ) := by
        have hm : (m : ℝ) = -(k : ℝ) := by simp [m]
        rw [hm]; linarith
      have hm0 : (0 : ℤ) ≤ m := by
        by_contra hlt; push Not at hlt
        have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      have hmM : m < (M : ℤ) := by
        by_contra hge; push Not at hge
        have hm_ge : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        nlinarith [Real.pi_pos]
      let j : Fin M := ⟨m.toNat, by omega⟩
      refine ⟨j, Or.inl ?_⟩
      have hjm : (j : ℝ) = (m : ℝ) := by
        have h1 : ((j : ℕ) : ℤ) = m := by simp only [j]; omega
        exact_mod_cast h1
      simp only [st, hjm]
      field_simp [hMne]
      linarith
    · -- alpha = 2 * k * pi - M * delta => M * delta = 2 * k * pi - alpha
      have hk1 : (1 : ℤ) ≤ k := by
        by_contra hlt; push Not at hlt
        have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega : k < 1)
        nlinarith [Real.pi_pos]
      have hkM : k ≤ (M : ℤ) := by
        by_contra hgt; push Not at hgt
        have hk_ge : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [Real.pi_pos]
      let j : Fin M := ⟨(k - 1).toNat, by omega⟩
      refine ⟨j, Or.inr ?_⟩
      have hjk : (j : ℝ) + 1 = (k : ℝ) := by
        have h1 : ((j : ℕ) : ℤ) + 1 = k := by simp only [j]; omega
        exact_mod_cast h1
      simp only [un]
      field_simp [hMne]
      nlinarith [hjk, hk]

theorem solution_coupled_oscillator_bistability_stimulus_bifurcation_and_arnold_tongues :
    StatementCoupledOscillatorBistabilityStimulusBifurcationAndArnoldTongues := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Harmonic-averaging Fourier integrals and saturation bound
    intro d0 q hd0 hq
    have hcontG := oscGain_continuous d0 q hd0 (le_of_lt hq)
    have hsin2 : oscFourierSin2 d0 q = 0 := by
      unfold oscFourierSin2
      have h := integral_sin_even_mul_oscGain 1 d0 q
      simp only [Nat.cast_one, mul_one] at h
      rw [h, mul_zero]
    have hsin4 : ∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin (4 * th) * oscGain d0 q th = 0 := by
      have h := integral_sin_even_mul_oscGain 2 d0 q
      have hEq : ∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin (4 * th) * oscGain d0 q th =
          ∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * ((2 : ℕ) : ℝ) * th) * oscGain d0 q th :=
        intervalIntegral.integral_congr (fun th _ => by congr 2; push_cast; ring)
      rw [hEq, h]
    have hc1_zero : oscFourierCos 1 d0 0 = 0 := by
      unfold oscFourierCos oscGain
      simp only [zero_mul, add_zero, Nat.cast_one, mul_one]
      have hconst : ∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * th) * (1 / Real.sqrt d0) =
          (1 / Real.sqrt d0) * ∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * th) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun th _ => mul_comm _ _)
      have hcos0 : ∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * th) = 0 := by
        have hF : ∀ th ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun x => Real.sin (2 * x) / 2) (Real.cos (2 * th)) th := fun th _ => by
          have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 th := by
            simpa using (hasDerivAt_id' th).const_mul (2 : ℝ)
          exact (((Real.hasDerivAt_sin (2 * th)).comp th hlin).div_const 2).congr_deriv (by ring)
        have hc2 : Continuous (fun th : ℝ => Real.cos (2 * th)) :=
          Real.continuous_cos.comp (continuous_const.mul continuous_id)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (hc2.intervalIntegrable 0 (2 * Real.pi))]
        have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
          rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring, Real.sin_nat_mul_pi]
        rw [h4pi]; simp
      rw [hconst, hcos0, mul_zero, mul_zero]
    have hstim_pos : 0 < oscStimWeight d0 q := by
      unfold oscStimWeight
      apply mul_pos (by positivity)
      refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        ((Real.continuous_sin.pow 2).mul hcontG).continuousOn
        (fun th _ => mul_nonneg (sq_nonneg _) (by unfold oscGain; positivity))
        ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      simp only [Real.sin_pi_div_two, one_pow, one_mul, oscGain]
      positivity
    refine ⟨hsin2, hc1_zero, oscFourierCos_one_pos d0 q hd0 hq,
      oscFourierCos_one_sat_bound d0 q hd0 hq, oscFourierCos_two_pos d0 q hd0 hq, hstim_pos, ?_⟩
    intro delta
    refine ⟨?_, ?_, ?_⟩
    · -- 1:1 averaging
      have hfn : ∀ th : ℝ,
          Real.cos (2 * (th + delta)) * oscGain d0 q th =
            Real.cos (2 * delta) * (Real.cos (2 * th) * oscGain d0 q th) -
            Real.sin (2 * delta) * (Real.sin (2 * th) * oscGain d0 q th) := fun th => by
        rw [show 2 * (th + delta) = 2 * th + 2 * delta by ring, Real.cos_add]; ring
      have hc1 : Continuous (fun th : ℝ => Real.cos (2 * delta) * (Real.cos (2 * th) * oscGain d0 q th)) :=
        continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcontG)
      have hc2 : Continuous (fun th : ℝ => Real.sin (2 * delta) * (Real.sin (2 * th) * oscGain d0 q th)) :=
        continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcontG)
      rw [intervalIntegral.integral_congr (fun th _ => hfn th),
          intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (2 * Real.pi))
            (hc2.intervalIntegrable 0 (2 * Real.pi)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hs0 := integral_sin_even_mul_oscGain 1 d0 q
      simp only [Nat.cast_one, mul_one] at hs0
      rw [hs0, mul_zero, sub_zero]
      unfold oscFourierCos
      simp only [Nat.cast_one, mul_one]; ring
    · -- 1:2 averaging
      have hfn : ∀ th : ℝ,
          Real.cos (2 * (2 * th + delta)) * oscGain d0 q th =
            Real.cos (2 * delta) * (Real.cos (4 * th) * oscGain d0 q th) -
            Real.sin (2 * delta) * (Real.sin (4 * th) * oscGain d0 q th) := fun th => by
        rw [show 2 * (2 * th + delta) = 4 * th + 2 * delta by ring, Real.cos_add]; ring
      have hc1 : Continuous (fun th : ℝ => Real.cos (2 * delta) * (Real.cos (4 * th) * oscGain d0 q th)) :=
        continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcontG)
      have hc2 : Continuous (fun th : ℝ => Real.sin (2 * delta) * (Real.sin (4 * th) * oscGain d0 q th)) :=
        continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcontG)
      rw [intervalIntegral.integral_congr (fun th _ => hfn th),
          intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (2 * Real.pi))
            (hc2.intervalIntegrable 0 (2 * Real.pi)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin4,
          mul_zero, sub_zero]
      unfold oscFourierCos
      have h4 : ∀ th : ℝ, Real.cos (2 * ((2 : ℕ) : ℝ) * th) * oscGain d0 q th =
          Real.cos (4 * th) * oscGain d0 q th := fun th => by congr 2; push_cast; ring
      rw [intervalIntegral.integral_congr (fun th _ => h4 th)]
      ring
    · -- Stimulus first-harmonic averaging
      have hfn : ∀ th : ℝ,
          Real.sin (th + delta + Real.pi / 4) * Real.sin th * oscGain d0 q th =
            Real.cos (delta + Real.pi / 4) * ((Real.sin th) ^ 2 * oscGain d0 q th) +
            (Real.sin (delta + Real.pi / 4) / 2) * (Real.sin (2 * th) * oscGain d0 q th) := fun th => by
        rw [show th + delta + Real.pi / 4 = th + (delta + Real.pi / 4) by ring,
            Real.sin_add, Real.sin_two_mul]
        ring
      have hc1 : Continuous (fun th : ℝ => Real.cos (delta + Real.pi / 4) * ((Real.sin th) ^ 2 * oscGain d0 q th)) :=
        continuous_const.mul ((Real.continuous_sin.pow 2).mul hcontG)
      have hc2 : Continuous (fun th : ℝ => (Real.sin (delta + Real.pi / 4) / 2) * (Real.sin (2 * th) * oscGain d0 q th)) :=
        continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcontG)
      rw [intervalIntegral.integral_congr (fun th _ => hfn th),
          intervalIntegral.integral_add (hc1.intervalIntegrable 0 (2 * Real.pi))
            (hc2.intervalIntegrable 0 (2 * Real.pi)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hs0 := integral_sin_even_mul_oscGain 1 d0 q
      simp only [Nat.cast_one, mul_one] at hs0
      rw [hs0, mul_zero, add_zero]
      unfold oscStimWeight; ring
  · -- Part 2: Second-harmonic Adler Arnold tongue (M = 2)
    intro dOmega K2 hK2
    constructor
    · intro hdet
      obtain ⟨hpts, _, _, _⟩ := adler_M_harmonic_complete 2 dOmega K2 (by norm_num) hK2 hdet
      set alpha := Real.arccos (-dOmega / K2)
      let st : Fin 2 → ℝ := fun j => (alpha + 2 * Real.pi * (j : ℝ)) / (2 : ℝ)
      let un : Fin 2 → ℝ := fun j => (2 * Real.pi - alpha + 2 * Real.pi * (j : ℝ)) / (2 : ℝ)
      have h0 := hpts 0
      have h1 := hpts 1
      have hratio_gt : -1 < -dOmega / K2 := by
        rw [lt_div_iff₀ hK2]; linarith [(abs_lt.mp hdet).2]
      have hratio_lt : -dOmega / K2 < 1 := by
        rw [div_lt_iff₀ hK2]; linarith [(abs_lt.mp hdet).1]
      have halpha_lt : alpha < Real.pi := by
        unfold alpha
        rw [← Real.arccos_neg_one]
        exact Real.arccos_lt_arccos (le_refl (-1)) hratio_gt (le_of_lt hratio_lt)
      refine ⟨st 0, st 1, un 0, un 1, h0.1, ?_, ?_, ?_, h0.2.2.2.1, h1.2.2.2.1,
        h0.2.2.2.2.1, h1.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · simp only [st, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]; linarith
      · simp only [st, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; ring
      · simp only [un, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; ring
      · exact (h0.2.2.2.2.2.1).congr_deriv (by push_cast; ring)
      · exact (h1.2.2.2.2.2.1).congr_deriv (by push_cast; ring)
      · exact (h0.2.2.2.2.2.2).congr_deriv (by push_cast; ring)
      · exact (h1.2.2.2.2.2.2).congr_deriv (by push_cast; ring)
    · intro hgt delta hzero
      unfold adlerHarmonic at hzero
      have hle : |K2 * Real.cos ((2 : ℕ) * delta)| ≤ K2 := by
        rw [abs_mul, abs_of_pos hK2]
        exact mul_le_of_le_one_right (le_of_lt hK2) (Real.abs_cos_le_one _)
      have heq : |dOmega| = |K2 * Real.cos ((2 : ℕ) * delta)| := by
        have : dOmega = -(K2 * Real.cos ((2 : ℕ) * delta)) := by linarith
        rw [this, abs_neg]
      linarith
  · -- Part 3: Exact stimulus bifurcation factorization
    intro K2 K1 sigma u
    unfold stimCoupling
    rw [show 2 * (u - Real.pi / 4) = 2 * u - Real.pi / 2 by ring,
        show u - Real.pi / 4 + Real.pi / 4 = u by ring,
        Real.cos_sub_pi_div_two, Real.sin_two_mul]
    ring
  · -- Part 4: Subcritical bistability vs supercritical monostability (K1 = 2 K2)
    intro K2 K1 hK2 hK1
    have hfac : ∀ sigma delta : ℝ,
        stimCoupling K2 K1 sigma delta =
          Real.cos (delta + Real.pi / 4) * (2 * K2 * Real.sin (delta + Real.pi / 4) + sigma * K1) :=
      fun sigma delta => by
        unfold stimCoupling
        rw [show 2 * delta = 2 * (delta + Real.pi / 4) - Real.pi / 2 by ring,
            Real.cos_sub_pi_div_two, Real.sin_two_mul]
        ring
    have hderiv_s : ∀ sigma delta : ℝ,
        HasDerivAt (stimCoupling K2 K1 sigma)
          (-2 * K2 * Real.sin (2 * delta) - sigma * K1 * Real.sin (delta + Real.pi / 4)) delta := by
      intro sigma delta
      unfold stimCoupling
      have hlin1 : HasDerivAt (fun x : ℝ => 2 * x) 2 delta := by
        simpa using (hasDerivAt_id' delta).const_mul (2 : ℝ)
      have hlin2 : HasDerivAt (fun x : ℝ => x + Real.pi / 4) 1 delta :=
        (hasDerivAt_id' delta).add_const (Real.pi / 4)
      have h1 : HasDerivAt (fun x : ℝ => K2 * Real.cos (2 * x))
          (K2 * (-Real.sin (2 * delta) * 2)) delta :=
        ((Real.hasDerivAt_cos (2 * delta)).comp delta hlin1).const_mul K2
      have h2 : HasDerivAt (fun x : ℝ => sigma * K1 * Real.cos (x + Real.pi / 4))
          (sigma * K1 * (-Real.sin (delta + Real.pi / 4) * 1)) delta :=
        ((Real.hasDerivAt_cos (delta + Real.pi / 4)).comp delta hlin2).const_mul (sigma * K1)
      exact (h1.fun_add h2).congr_deriv (by ring)
    refine ⟨?_, ?_, ?_⟩
    · intro sigma
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfac, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_mul]
      · rw [hfac, show 5 * Real.pi / 4 + Real.pi / 4 = 3 * Real.pi / 2 by ring,
            show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_two]; ring
      · refine (hderiv_s sigma (Real.pi / 4)).congr_deriv ?_
        rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
            show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
        ring
      · refine (hderiv_s sigma (5 * Real.pi / 4)).congr_deriv ?_
        rw [show 2 * (5 * Real.pi / 4) = Real.pi / 2 + 2 * Real.pi by ring,
            show 5 * Real.pi / 4 + Real.pi / 4 = Real.pi / 2 + Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
        ring
    · intro hsub
      refine ⟨by linarith, by linarith, ?_⟩
      set r := -K1 / (2 * K2)
      have hr_gt : -1 < r := by rw [lt_div_iff₀ (by linarith)]; linarith
      have hr_le : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      set u2 := Real.arcsin r
      set u1 := -Real.pi - u2
      have hu2_gt : -(Real.pi / 2) < u2 := by
        unfold u2
        rw [← Real.arcsin_neg_one]
        exact Real.arcsin_lt_arcsin (le_refl (-1)) hr_gt (by linarith)
      have hu2_le : u2 ≤ 0 := by
        unfold u2
        rw [← Real.arcsin_zero]
        exact Real.arcsin_le_arcsin hr_le
      have hsin_u2 : Real.sin u2 = r := Real.sin_arcsin (le_of_lt hr_gt) (by linarith)
      have hsin_u1 : Real.sin u1 = r := by
        simp only [u1]
        rw [show -Real.pi - u2 = -(u2 + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi,
            neg_neg, hsin_u2]
      refine ⟨u1, u2, by linarith, by linarith, by linarith, hu2_le, ?_, ?_⟩
      · rw [hfac, show u1 - Real.pi / 4 + Real.pi / 4 = u1 by ring, hsin_u1]
        have : 2 * K2 * r + 1 * K1 = 0 := by simp only [r]; field_simp [ne_of_gt hK2]; ring
        rw [this, mul_zero]
      · rw [hfac, show u2 - Real.pi / 4 + Real.pi / 4 = u2 by ring, hsin_u2]
        have : 2 * K2 * r + 1 * K1 = 0 := by simp only [r]; field_simp [ne_of_gt hK2]; ring
        rw [this, mul_zero]
    · intro hsup
      have hpos_p : ∀ u : ℝ, 0 < 2 * K2 * Real.sin u + 1 * K1 := fun u => by
        nlinarith [Real.neg_one_le_sin u]
      have hneg_m : ∀ u : ℝ, 2 * K2 * Real.sin u + (-1) * K1 < 0 := fun u => by
        nlinarith [Real.sin_le_one u]
      refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · intro delta h1 h2
        rw [hfac]
        exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (hpos_p _)
      · intro delta h1 h2
        rw [hfac]
        have hcos : Real.cos (delta + Real.pi / 4) < 0 := by
          have := Real.cos_pos_of_mem_Ioo (x := delta - 3 * Real.pi / 4)
            ⟨by linarith, by linarith⟩
          rw [show delta + Real.pi / 4 = (delta - 3 * Real.pi / 4) + Real.pi by ring,
              Real.cos_add_pi]
          linarith
        exact mul_neg_of_neg_of_pos hcos (hpos_p _)
      · intro delta h1 h2
        rw [hfac]
        have hcos : Real.cos (delta + Real.pi / 4) < 0 := by
          have := Real.cos_pos_of_mem_Ioo (x := delta - 3 * Real.pi / 4)
            ⟨by linarith, by linarith⟩
          rw [show delta + Real.pi / 4 = (delta - 3 * Real.pi / 4) + Real.pi by ring,
              Real.cos_add_pi]
          linarith
        exact mul_pos_of_neg_of_neg hcos (hneg_m _)
      · intro delta h1 h2
        rw [hfac]
        have hcos : 0 < Real.cos (delta + Real.pi / 4) := by
          rw [show delta + Real.pi / 4 = (delta - 7 * Real.pi / 4) + 2 * Real.pi by ring,
              Real.cos_add_two_pi]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        exact mul_neg_of_pos_of_neg hcos (hneg_m _)

/-! ## Theorem 5: Multi-item M-harmonic capacity, S8D, S9 phase precession, & Erratum 5 -/

theorem solution_multi_item_phase_capacity_and_phase_precession_s9_audit :
    StatementMultiItemPhaseCapacityAndPhasePrecessionS9Audit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: General M-harmonic phase-coding capacity (S8 Fig)
    exact adler_M_harmonic_complete
  · -- Part 2: S8D Fig opposite-phase saturation harmonic cancellation & 4*phi positivity
    intro d0 q hd0 hq
    have hcontG := oscGain_continuous d0 q hd0 (le_of_lt hq)
    have hH_eq : ∀ phi : ℝ, orthSatSum d0 q phi = oscGain d0 q (phi + Real.pi / 2) + oscGain d0 q phi :=
      fun phi => by simp only [orthSatSum, oscGain, Real.sin_add_pi_div_two]
    have hH_per : ∀ phi : ℝ, orthSatSum d0 q (phi + Real.pi / 2) = orthSatSum d0 q phi := fun phi => by
      simp only [orthSatSum, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
      ring
    have hH_cont : Continuous (orthSatSum d0 q) := by
      have h : Continuous (fun phi : ℝ => oscGain d0 q (phi + Real.pi / 2) + oscGain d0 q phi) :=
        (hcontG.comp (continuous_id.add continuous_const)).add hcontG
      simpa [← hH_eq] using h
    have hint_cos2 : ∫ phi in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * phi) * orthSatSum d0 q phi = 0 := by
      let f : ℝ → ℝ := fun phi => Real.cos (2 * phi) * orthSatSum d0 q phi
      have hf_cont : Continuous f :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hH_cont
      have hanti : ∀ phi : ℝ, f (phi + Real.pi / 2) = -f phi := fun phi => by
        simp only [f, hH_per, show 2 * (phi + Real.pi / 2) = 2 * phi + Real.pi by ring,
          Real.cos_add_pi]
        ring
      have hper2 : ∀ phi : ℝ, f (phi + 2 * Real.pi) = f phi := fun phi => by
        have hstep : orthSatSum d0 q (phi + 2 * Real.pi) = orthSatSum d0 q phi := by
          rw [show phi + 2 * Real.pi = (((phi + Real.pi / 2) + Real.pi / 2) + Real.pi / 2) + Real.pi / 2 by ring]
          rw [hH_per, hH_per, hH_per, hH_per]
        simp only [f, hstep]
        rw [show 2 * (phi + 2 * Real.pi) = 2 * phi + (2 : ℕ) * (2 * Real.pi) by ring,
            Real.cos_add_nat_mul_two_pi]
      have hshift_eq : ∫ phi in (0 : ℝ)..(2 * Real.pi), f (phi + Real.pi / 2) =
          ∫ phi in (0 : ℝ)..(2 * Real.pi), f phi := by
        rw [intervalIntegral.integral_comp_add_right]
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
          (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) (2 * Real.pi))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) (2 * Real.pi))
          (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (2 * Real.pi) (2 * Real.pi + Real.pi / 2))
        have htail : ∫ phi in (2 * Real.pi)..(2 * Real.pi + Real.pi / 2), f phi =
            ∫ phi in (0 : ℝ)..(Real.pi / 2), f phi := by
          have h := intervalIntegral.integral_comp_add_right (f := f) (a := 0) (b := Real.pi / 2)
            (2 * Real.pi)
          simp only [zero_add, add_comm (Real.pi / 2) (2 * Real.pi)] at h
          rw [← h]
          exact intervalIntegral.integral_congr (fun phi _ => hper2 phi)
        simp only [zero_add] at h2 ⊢
        linarith
      have hneg : ∫ phi in (0 : ℝ)..(2 * Real.pi), f (phi + Real.pi / 2) =
          -(∫ phi in (0 : ℝ)..(2 * Real.pi), f phi) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr (fun phi _ => hanti phi)
      linarith
    have hint_cos4 : ∫ phi in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * phi) * orthSatSum d0 q phi =
        4 * Real.pi * oscFourierCos 2 d0 q := by
      have h1 : ∀ phi : ℝ, Real.cos (4 * phi) * orthSatSum d0 q phi =
          Real.cos (4 * phi) * oscGain d0 q (phi + Real.pi / 2) +
          Real.cos (4 * phi) * oscGain d0 q phi := fun phi => by rw [hH_eq]; ring
      have hcA : Continuous (fun phi : ℝ => Real.cos (4 * phi) * oscGain d0 q (phi + Real.pi / 2)) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (hcontG.comp (continuous_id.add continuous_const))
      have hcB : Continuous (fun phi : ℝ => Real.cos (4 * phi) * oscGain d0 q phi) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcontG
      rw [intervalIntegral.integral_congr (fun phi _ => h1 phi),
          intervalIntegral.integral_add (hcA.intervalIntegrable 0 (2 * Real.pi))
            (hcB.intervalIntegrable 0 (2 * Real.pi))]
      let g4 : ℝ → ℝ := fun phi => Real.cos (4 * phi) * oscGain d0 q phi
      have hg4_cont : Continuous g4 := hcB
      have hg4_per : ∀ phi : ℝ, g4 (phi + 2 * Real.pi) = g4 phi := fun phi => by
        simp only [g4]
        rw [show 4 * (phi + 2 * Real.pi) = 4 * phi + (4 : ℕ) * (2 * Real.pi) by ring,
            Real.cos_add_nat_mul_two_pi,
            show phi + 2 * Real.pi = (phi + Real.pi) + Real.pi by ring,
            oscGain_add_pi, oscGain_add_pi]
      have hshift : ∫ phi in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * phi) * oscGain d0 q (phi + Real.pi / 2) =
          ∫ phi in (0 : ℝ)..(2 * Real.pi), g4 phi := by
        have hcon : ∫ phi in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * phi) * oscGain d0 q (phi + Real.pi / 2) =
            ∫ phi in (0 : ℝ)..(2 * Real.pi), g4 (phi + Real.pi / 2) :=
          intervalIntegral.integral_congr (fun phi _ => by
            simp only [g4, show 4 * (phi + Real.pi / 2) = 4 * phi + 2 * Real.pi by ring,
              Real.cos_add_two_pi])
        rw [hcon, intervalIntegral.integral_comp_add_right]
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hg4_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
          (hg4_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) (2 * Real.pi))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hg4_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) (2 * Real.pi))
          (hg4_cont.intervalIntegrable (μ := MeasureTheory.volume) (2 * Real.pi) (2 * Real.pi + Real.pi / 2))
        have htail : ∫ phi in (2 * Real.pi)..(2 * Real.pi + Real.pi / 2), g4 phi =
            ∫ phi in (0 : ℝ)..(Real.pi / 2), g4 phi := by
          have h := intervalIntegral.integral_comp_add_right (f := g4) (a := 0) (b := Real.pi / 2)
            (2 * Real.pi)
          simp only [zero_add, add_comm (Real.pi / 2) (2 * Real.pi)] at h
          rw [← h]
          exact intervalIntegral.integral_congr (fun phi _ => hg4_per phi)
        simp only [zero_add] at h2 ⊢
        linarith
      rw [hshift]
      unfold oscFourierCos
      have h4 : ∀ phi : ℝ, Real.cos (2 * ((2 : ℕ) : ℝ) * phi) * oscGain d0 q phi = g4 phi :=
        fun phi => by simp only [g4]; congr 2; push_cast; ring
      rw [intervalIntegral.integral_congr (fun phi _ => h4 phi)]
      field_simp [ne_of_gt Real.pi_pos]; ring
    refine ⟨hH_per, hint_cos2, hint_cos4, ?_⟩
    rw [hint_cos4]
    exact mul_pos (by positivity) (oscFourierCos_two_pos d0 q hd0 hq)
  · -- Part 3: S9 Fig continuous phase precession (e081)
    intro a b c ha hb hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s th delta R dStar
      have hD1 : 0 < b + c * (Real.sin (Real.pi / 2 * s)) ^ 2 := by positivity
      have hD2 : 0 < b + c * (Real.cos (Real.pi / 2 * s)) ^ 2 := by positivity
      have hA1 : 0 < precessionA1 a b c s := by unfold precessionA1; positivity
      have hA2 : 0 < precessionA2 a b c s := by unfold precessionA2; positivity
      have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
      have hratio : precessionA2 a b c s / precessionA1 a b c s =
          Real.sqrt ((b + c * (Real.sin (Real.pi / 2 * s)) ^ 2) /
            (b + c * (Real.cos (Real.pi / 2 * s)) ^ 2)) := by
        unfold precessionA1 precessionA2
        rw [Real.sqrt_div (le_of_lt hD1)]
        field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.mpr hD1), ne_of_gt (Real.sqrt_pos.mpr hD2)]
      have hdStar_pos : 0 < dStar := by
        unfold dStar precessionLockedPhase
        exact arctan_pos_of_pos (Real.sqrt_pos.mpr (div_pos hD1 hD2))
      have hdStar_lt : dStar < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hcos_d : Real.cos dStar = precessionA1 a b c s / R := by
        unfold dStar precessionLockedPhase
        rw [← hratio, Real.cos_arctan]
        have h1 : 1 + (precessionA2 a b c s / precessionA1 a b c s) ^ 2 =
            (precessionA1 a b c s ^ 2 + precessionA2 a b c s ^ 2) / precessionA1 a b c s ^ 2 := by
          field_simp [ne_of_gt hA1]
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hA1)]
        simp only [R]
        field_simp [ne_of_gt hRpos, ne_of_gt hA1]
      have hsin_d : Real.sin dStar = precessionA2 a b c s / R := by
        unfold dStar precessionLockedPhase
        rw [← hratio, Real.sin_arctan]
        have h1 : 1 + (precessionA2 a b c s / precessionA1 a b c s) ^ 2 =
            (precessionA1 a b c s ^ 2 + precessionA2 a b c s ^ 2) / precessionA1 a b c s ^ 2 := by
          field_simp [ne_of_gt hA1]
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hA1)]
        simp only [R]
        field_simp [ne_of_gt hRpos, ne_of_gt hA1]
      have hred : ∀ d : ℝ,
          precessionCouplingE081 a b c s th (th + d) = -R * Real.sin (d - dStar) := fun d => by
        unfold precessionCouplingE081
        rw [show th - (th + d) = -d by ring, Real.sin_neg, Real.cos_neg, Real.sin_sub,
            hcos_d, hsin_d]
        field_simp [ne_of_gt hRpos]; ring
      have hd_fun : (fun d : ℝ => precessionCouplingE081 a b c s th (th + d)) =
          fun d => -R * Real.sin (d - dStar) := funext hred
      refine ⟨hRpos, hdStar_pos, hdStar_lt, hred delta, ?_, ?_, ?_, ?_⟩
      · rw [hred, sub_self, Real.sin_zero, mul_zero]
      · rw [hred, show dStar + Real.pi - dStar = Real.pi by ring, Real.sin_pi, mul_zero]
      · rw [hd_fun]
        have hsub : HasDerivAt (fun d : ℝ => d - dStar) 1 dStar := (hasDerivAt_id' dStar).sub_const dStar
        have h := hsub.sin.const_mul (-R)
        exact h.congr_deriv (by simp [Real.cos_zero])
      · rw [hd_fun]
        have hsub : HasDerivAt (fun d : ℝ => d - dStar) 1 (dStar + Real.pi) :=
          (hasDerivAt_id' (dStar + Real.pi)).sub_const dStar
        have h := hsub.sin.const_mul (-R)
        exact h.congr_deriv (by
          rw [show dStar + Real.pi - dStar = Real.pi by ring, Real.cos_pi]; ring)
    · -- Midpoint s = 1/2 gives pi/4
      unfold precessionLockedPhase
      rw [show Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 by ring,
          Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hpos : 0 < b + c * (Real.sqrt 2 / 2) ^ 2 := by positivity
      rw [div_self (ne_of_gt hpos), Real.sqrt_one, Real.arctan_one]
    · -- Strict monotonicity on [0, 1]
      intro s1 s2 hs1 hlt hs2
      unfold precessionLockedPhase
      apply Real.arctan_strictMono
      apply Real.sqrt_lt_sqrt (by positivity)
      have hsin_lt : Real.sin (Real.pi / 2 * s1) < Real.sin (Real.pi / 2 * s2) :=
        Real.strictMonoOn_sin
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (mul_lt_mul_of_pos_left hlt (by positivity))
      have hcos_lt : Real.cos (Real.pi / 2 * s2) < Real.cos (Real.pi / 2 * s1) :=
        Real.strictAntiOn_cos
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (mul_lt_mul_of_pos_left hlt (by positivity))
      have hs1_nn : 0 ≤ Real.sin (Real.pi / 2 * s1) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hc2_nn : 0 ≤ Real.cos (Real.pi / 2 * s2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hsin_sq : (Real.sin (Real.pi / 2 * s1)) ^ 2 < (Real.sin (Real.pi / 2 * s2)) ^ 2 := by
        nlinarith
      have hcos_sq : (Real.cos (Real.pi / 2 * s2)) ^ 2 < (Real.cos (Real.pi / 2 * s1)) ^ 2 := by
        nlinarith
      have hnum : b + c * (Real.sin (Real.pi / 2 * s1)) ^ 2 <
          b + c * (Real.sin (Real.pi / 2 * s2)) ^ 2 := by nlinarith
      have hden : b + c * (Real.cos (Real.pi / 2 * s2)) ^ 2 <
          b + c * (Real.cos (Real.pi / 2 * s1)) ^ 2 := by nlinarith
      have hD1 : 0 < b + c * (Real.cos (Real.pi / 2 * s1)) ^ 2 := by positivity
      have hD2 : 0 < b + c * (Real.cos (Real.pi / 2 * s2)) ^ 2 := by positivity
      rw [div_lt_div_iff₀ hD1 hD2]
      exact mul_lt_mul hnum (le_of_lt hden) hD2 (by positivity)
    · -- Total precession span
      unfold precessionLockedPhase
      simp only [mul_one, mul_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
        Real.sin_zero, Real.cos_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero, mul_one]
      have hinv : Real.sqrt ((b + c) / b) = (Real.sqrt (b / (b + c)))⁻¹ := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), inv_div]
      rw [hinv, Real.arctan_inv_of_pos (by positivity)]
      ring
  · -- Part 4: Verbatim Erratum 5 audit (S9 Fig e080 vs e081)
    intro gamma r th phi hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [polarTwoOscInput, zero_mul, zero_add, add_zero, Real.sin_sub]; ring
    · simp only [polarTwoOscInput, zero_mul, zero_add, add_zero, Real.sin_add]; ring
    · simp only [polarTwoOscInput, zero_mul, zero_add, add_zero, Real.cos_sub]; ring
    · intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [polarTwoOscInput, Real.sin_zero, Real.cos_zero]
      · simp [polarTwoOscInput, Real.sin_zero, Real.cos_zero]; ring
      · simp only [polarTwoOscInput, Real.sin_pi_div_four, Real.cos_pi_div_four,
          zero_mul, zero_add, add_zero]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [ne_of_gt hr]; nlinarith [hsq]
      · simp only [polarTwoOscInput, Real.sin_pi_div_four, Real.cos_pi_div_four,
          zero_mul, zero_add, add_zero]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [ne_of_gt hr]; nlinarith [hsq]

end BioProblems.WorkingMemoryRNNLimitCycles
