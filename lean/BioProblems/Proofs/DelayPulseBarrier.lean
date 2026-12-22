import BioProblems.Statements.DelayPulseBarrier

noncomputable section
namespace BioProblems.Proofs.DelayPulseBarrier
open BioProblems.Statements.DelayPulseBarrier

theorem solution_first_segment (t : ℝ) :
    HasDerivAt pulse (1/2-pulse t/2) t := by
  have h := (((hasDerivAt_id' t).neg.div_const 2).exp).const_sub 1
  convert h using 1 <;> first | rfl | (unfold pulse; simp only [Pi.neg_apply]; ring)

theorem solution_gap (t : ℝ) : pulse t < 1 := by
  unfold pulse; linarith [Real.exp_pos (-t/2)]

theorem solution_gap500 : 1-pulse 500 = Real.exp (-250) ∧ 0 < 1-pulse 500 := by
  constructor
  · unfold pulse; norm_num
  · linarith [solution_gap 500]

theorem solution_contraction (m : ℝ) (hm : 0 ≤ m) (h : m < 1) :
    0≤gain m ∧ gain m < 1 := by
  have h4 : m^4 ≤ m^3 := by nlinarith [mul_le_mul_of_nonneg_left h.le (pow_nonneg hm 3)]
  have hp : 0<1+m+m^2+m^3-m^4 := by nlinarith [sq_nonneg m]
  unfold gain
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by
    nlinarith [mul_pos (sub_pos.mpr h) hp])⟩

theorem solution_strict_recovery (m : ℝ) (hm : 0 < m) (h : m < 1) :
    2*hill m < m := by
  have he : 2*hill m=gain m*m := by unfold hill gain; ring
  rw [he]
  exact (mul_lt_of_lt_one_left hm (solution_contraction m hm.le h).2)

theorem solution_monotone (x y : ℝ) (hx : 0≤x) (h : x≤y) :
    hill x ≤ hill y := by
  have hy : 0≤y := hx.trans h
  unfold hill
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ hx h 5]

theorem solution_envelope (x m z w : ℝ) (hx : 0≤x) (hxm : x ≤ m) (hm : m < 1)
    (hw : 0≤w) (hw' : w≤1) (hz : z ≤ m) :
    w*z+(1-w)*(2*hill x) ≤ m := by
  have hb : 2*hill m ≤ m := by
    rcases (hx.trans hxm).eq_or_lt with he|hp
    · rw [← he]; norm_num [hill]
    exact (solution_strict_recovery m hp hm).le
  have hg := solution_monotone x m hx hxm
  nlinarith [mul_le_mul_of_nonneg_left hz hw,
    mul_le_mul_of_nonneg_left (show 2*hill x ≤ m by linarith) (sub_nonneg.mpr hw')]

theorem solution_no_positive_limsup (L : ℝ) (hl : 0≤L) (hu : L<1)
    (bound : L≤2*hill L) : L=0 := by
  by_contra he
  exact not_lt.mpr bound (solution_strict_recovery L (lt_of_le_of_ne hl (Ne.symm he)) hu)

theorem solution_turn (z : ℝ) (hz : 0<z) : hill 0-z/2<0 := by
  norm_num [hill]; linarith

theorem solution_comparison (x : ℝ → ℝ) (τ s t b : ℝ) (hc : Continuous x) (hst : s≤t)
    (hd : ∀ v, s<v → HasDerivAt x (hill (x (v-τ))-x v/2) v)
    (hb : ∀ v, s<v → v<t → 2*hill (x (v-τ)) ≤ b) :
    Real.exp ((t-s)/2)*(x t-b) ≤ x s-b := by
  let f := fun v => Real.exp ((v-s)/2)*(x v-b)
  let g := fun v => Real.exp ((v-s)/2)*(hill (x (v-τ))-b/2)
  have hf : AntitoneOn f (Set.Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc s t)
    · unfold f; fun_prop
    · intro v hv
      rw [interior_Icc] at hv
      have h := ((((hasDerivAt_id' v).sub_const s).div_const 2).exp).mul ((hd v hv.1).sub_const b)
      apply HasDerivAt.hasDerivWithinAt
      convert h using 1 <;> first | rfl | (unfold g; ring)
    · intro v hv
      rw [interior_Icc] at hv
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hb v hv.1 hv.2])
  simpa [f] using hf (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst

theorem solution_global_barrier (x : ℝ → ℝ) (τ d : ℝ) (ht : 0<τ) (hd : 0≤d)
    (hc : Continuous x) (hn : ∀ t, 0 ≤ x t)
    (hist : ∀ v, v≤0 → x v=0) (pulseEq : ∀ v, 0≤v → v≤d → x v=pulse v)
    (ode : ∀ v, d<v → HasDerivAt x (hill (x (v-τ))-x v/2) v) :
    ∀ t, x t ≤ pulse d := by
  have hb : ∀ t, t≤d → x t ≤ pulse d := by
    intro t h
    rcases le_total 0 t with g|g
    · rw [pulseEq t g h]; unfold pulse
      exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
    rw [hist t g,← pulseEq d hd le_rfl]
    exact hn d
  have hm : 0 ≤ pulse d := by rw [← pulseEq d hd le_rfl]; exact hn d
  have hi : 2*hill (pulse d) ≤ pulse d := by
    rcases hm.eq_or_lt with e|h
    · rw [← e]; norm_num [hill]
    exact (solution_strict_recovery _ h (solution_gap d)).le
  have hh : ∀ n : ℕ, ∀ t : ℝ, t≤d+n*τ → x t ≤ pulse d := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro t h
      push_cast at h
      rcases le_total t d with g|g
      · exact hb t g
      have hu := solution_comparison x τ d t (pulse d) hc g ode (by
        intro v _ hvt
        have h1 := solution_monotone _ _ (hn (v-τ)) (ih (v-τ) (by linarith))
        linarith)
      by_contra! hlt
      have g₁ := mul_pos (Real.exp_pos ((t-d)/2)) (sub_pos.mpr hlt)
      linarith [hb d le_rfl]
  intro t
  obtain ⟨n,h⟩ := exists_nat_gt ((t-d)/τ)
  exact hh n t (by linarith [(div_lt_iff₀ ht).mp h])

theorem solution_uniform_rate (x m : ℝ) (hx : 0 ≤ x) (hx' : x ≤ m) (hm : m < 1) :
    2*hill x ≤ ((1+m)/2)*x := by
  have h1 : x^4≤x^3 := by nlinarith [mul_le_mul_of_nonneg_left (hx'.trans hm.le) (pow_nonneg hx 3)]
  have h2 : x^5≤1 := pow_le_one₀ hx (hx'.trans hm.le)
  have h3 : 0 ≤ x+x^2+x^3-x^4 := by nlinarith
  have h4 : 4*x^4 ≤ (1+m)*(1+x^5) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr (hx'.trans hm.le)) h3]
  unfold hill
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h4 hx]

theorem solution_decay (x : ℝ → ℝ) (τ d m : ℝ) (ht : 0<τ) (hm : 0 ≤ m)
    (hm' : m < 1) (hc : Continuous x) (hn : ∀ t, 0 ≤ x t) (hu : ∀ t, x t ≤ m)
    (ode : ∀ v, d<v → HasDerivAt x (hill (x (v-τ))-x v/2) v) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  let q := (3+m)/4
  have hq : 0<q := by unfold q; linarith
  have hq' : q<1 := by unfold q; linarith
  have step : ∀ n : ℕ, ∀ t : ℝ, d+n*(τ+2) ≤ t → x t ≤ q^n*m := by
    intro n
    induction n with
    | zero => intro t _; simpa using hu t
    | succ n ih =>
      intro t h
      push_cast at h
      let s := d+n*(τ+2)+τ
      let M := q^n*m
      let b := (1+m)/2*M
      have hs : d ≤ s := by
        have hh : 0≤(n:ℝ)*(τ+2) := by positivity
        unfold s; linarith
      have hg : s+2≤t := by unfold s; linarith
      have hc' := solution_comparison x τ s t b hc (by linarith)
        (fun v hv => ode v (hs.trans_lt hv)) (by
        intro v hv _
        apply (solution_uniform_rate _ _ (hn (v-τ)) (hu (v-τ)) hm').trans
        exact mul_le_mul_of_nonneg_left (ih (v-τ) (by unfold s at hv; linarith)) (by positivity))
      have he : 2 ≤ Real.exp ((t-s)/2) := by linarith [Real.add_one_le_exp ((t-s)/2)]
      have hxs : x s ≤ M := ih s (by unfold s; linarith)
      have hip : 0 ≤ M := by unfold M; positivity
      have hb : b ≤ M := by unfold b; nlinarith
      have bound : 2*(x t-b) ≤ M-b := by
        rcases le_total (x t) b with h1|h1
        · linarith
        exact (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h1)).trans (by linarith)
      rw [pow_succ,show q^n*q*m=(M+b)/2 by unfold b M q; ring]
      linarith
  have hg : Filter.Tendsto (fun n : ℕ => q^n*m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const m
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hh⟩ := (hg.eventually (gt_mem_nhds hε)).exists
  filter_upwards [Filter.eventually_ge_atTop (d+n*(τ+2))] with t h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn t)]
  exact (step n t h).trans_lt hh

end BioProblems.Proofs.DelayPulseBarrier
