import BioProblems.Statements.TsodyksMarkramSTPBifurcation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for the Deterministic 3D Tsodyks-Markram Short-Term Synaptic Plasticity Model

Proves the complete analytical and bifurcation theorems for Cortes, Desroches, Rodrigues,
Veltz, Munoz, and Sejnowski (2013), *Proc. Natl. Acad. Sci. USA* 110(41):16610-16615
(`arXiv:1309.7966`).
-/

namespace BioProblems.TsodyksMarkramSTPBifurcation

/-! ### Private analytic and algebraic helper lemmas -/

/-- First-exit barrier principle: if f is differentiable on R, f(0) > 0, and f'(s) > 0
    whenever s >= 0 and f(s) = 0, then f(t) > 0 for all t >= 0. -/
private lemma barrier_strict_pos {f f' : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt f (f' s) s)
    (h0 : 0 < f 0)
    (hbarrier : ∀ s, 0 ≤ s → f s = 0 → 0 < f' s) :
    ∀ t, 0 ≤ t → 0 < f t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  let S : Set ℝ := Set.Icc 0 t ∩ {s | f s ≤ 0}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  have hS_nonempty : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hle⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set s0 := sInf S
  have hs0_mem : s0 ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have hs0_nonneg : 0 ≤ s0 := hs0_mem.1.1
  have hs0_le_t : s0 ≤ t := hs0_mem.1.2
  have hfs0_le : f s0 ≤ 0 := hs0_mem.2
  have hs0_pos : 0 < s0 := by
    by_contra h0le
    have hs0_eq : s0 = 0 := le_antisymm (not_lt.mp h0le) hs0_nonneg
    rw [hs0_eq] at hfs0_le
    linarith
  have hpos_before : ∀ s, 0 ≤ s → s < s0 → 0 < f s := by
    intro s hs0' hlt
    by_contra hfs_le
    push Not at hfs_le
    have hmem : s ∈ S := ⟨⟨hs0', le_trans (le_of_lt hlt) hs0_le_t⟩, hfs_le⟩
    have hinf_le : s0 ≤ s := csInf_le hS_bdd hmem
    linarith
  have hfs0_eq : f s0 = 0 := by
    by_contra hne
    have hfs0_lt : f s0 < 0 := lt_of_le_of_ne hfs0_le hne
    have hnhds : {s | f s < 0} ∈ nhds s0 :=
      (isOpen_lt hf_cont continuous_const).mem_nhds hfs0_lt
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    set s := max (s0 / 2) (s0 - δ / 2)
    have hs_nonneg : 0 ≤ s := le_trans (by linarith) (le_max_left _ _)
    have hs_lt : s < s0 := max_lt (by linarith) (by linarith)
    have hs_dist : dist s s0 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have hge : s0 - δ / 2 ≤ s := le_max_right _ _
      linarith
    have hfs_neg : f s < 0 := hδ hs_dist
    have hfs_pos : 0 < f s := hpos_before s hs_nonneg hs_lt
    linarith
  have hf'_pos : 0 < f' s0 := hbarrier s0 hs0_nonneg hfs0_eq
  have htend := hasDerivAt_iff_tendsto_slope.mp (hderiv s0)
  have hpre : slope f s0 ⁻¹' Set.Ioi 0 ∈ nhdsWithin s0 {s0}ᶜ :=
    htend (isOpen_Ioi.mem_nhds hf'_pos)
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨δ, hδ_pos, hδ⟩ := hpre
  set s := max (s0 / 2) (s0 - δ / 2)
  have hs_nonneg : 0 ≤ s := le_trans (by linarith) (le_max_left _ _)
  have hs_lt : s < s0 := max_lt (by linarith) (by linarith)
  have hs_dist : dist s s0 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    have hge : s0 - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hsl_pos : 0 < slope f s0 s := hδ ⟨hs_dist, ne_of_lt hs_lt⟩
  rw [slope_def_field, hfs0_eq, sub_zero] at hsl_pos
  have hfs_pos : 0 < f s := hpos_before s hs_nonneg hs_lt
  have hden_neg : s - s0 < 0 := sub_neg.mpr hs_lt
  have hdiv_neg : f s / (s - s0) < 0 := div_neg_of_pos_of_neg hfs_pos hden_neg
  linarith

/-- Integrating-factor comparison lemma: if N'(s) <= C - gamma * N(s) for all s >= 0 with gamma > 0,
    then N(t) <= N(0) * exp (-gamma * t) + (C / gamma) * (1 - exp (-gamma * t)) for all t >= 0. -/
private lemma gronwall_linear_upper {N N' : ℝ → ℝ} {C gamma : ℝ}
    (hgamma : 0 < gamma)
    (hderiv : ∀ s, HasDerivAt N (N' s) s)
    (hineq : ∀ s, 0 ≤ s → N' s ≤ C - gamma * N s) :
    ∀ t, 0 ≤ t → N t ≤ N 0 * Real.exp (-gamma * t) + (C / gamma) * (1 - Real.exp (-gamma * t)) := by
  intro t ht
  let g : ℝ → ℝ := fun s => Real.exp (gamma * s) * (N s - C / gamma)
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (gamma * s) * (N' s + gamma * N s - C)) s := by
    intro s
    have he : HasDerivAt (fun x : ℝ => Real.exp (gamma * x)) (Real.exp (gamma * s) * gamma) s := by
      have hl : HasDerivAt (fun x : ℝ => gamma * x) gamma s := by
        simpa using (hasDerivAt_id s).const_mul gamma
      exact hl.exp
    have hmul : HasDerivAt g
        ((Real.exp (gamma * s) * gamma) * (N s - C / gamma) + Real.exp (gamma * s) * N' s) s :=
      he.mul ((hderiv s).sub_const (C / gamma))
    convert hmul using 1
    field_simp [ne_of_gt hgamma]
    ring
  have hgt : g t ≤ g 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g hlt
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c).deriv] at hc
      have hderiv_le : Real.exp (gamma * c) * (N' c + gamma * N c - C) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
          (by linarith [hineq c (le_of_lt hc_mem.1)])
      have hslope_le : (g t - g 0) / (t - 0) ≤ 0 := by linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg hslope_le (le_of_lt hlt)
      have hdiv : (g t - g 0) / (t - 0) * t = g t - g 0 := by
        rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt hlt)]
      linarith
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
  have hexp_pos : 0 < Real.exp (-gamma * t) := Real.exp_pos _
  have hm := mul_le_mul_of_nonneg_left hgt (le_of_lt hexp_pos)
  have hcancel : Real.exp (-gamma * t) * (Real.exp (gamma * t) * (N t - C / gamma)) =
      N t - C / gamma := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -gamma * t + gamma * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hcancel] at hm
  linarith

/-- Integrating-factor lower-barrier lemma: if y'(s) + rate * (y(s) - base) >= 0 for all s >= 0
    and y(0) >= base, then y(t) >= base for all t >= 0. -/
private lemma gronwall_lower_invariant {y y' : ℝ → ℝ} {base rate : ℝ}
    (hderiv : ∀ s, HasDerivAt y (y' s) s)
    (hy0 : base ≤ y 0)
    (hineq : ∀ s, 0 ≤ s → 0 ≤ y' s + rate * (y s - base)) :
    ∀ t, 0 ≤ t → base ≤ y t := by
  intro t ht
  let g : ℝ → ℝ := fun s => Real.exp (rate * s) * (y s - base)
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (rate * s) * (y' s + rate * (y s - base))) s := by
    intro s
    have he : HasDerivAt (fun x : ℝ => Real.exp (rate * x)) (Real.exp (rate * s) * rate) s := by
      have hl : HasDerivAt (fun x : ℝ => rate * x) rate s := by
        simpa using (hasDerivAt_id s).const_mul rate
      exact hl.exp
    have hmul : HasDerivAt g
        ((Real.exp (rate * s) * rate) * (y s - base) + Real.exp (rate * s) * y' s) s :=
      he.mul ((hderiv s).sub_const base)
    convert hmul using 1
    ring
  have hgt : g 0 ≤ g t := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g hlt
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c).deriv] at hc
      have hderiv_ge : 0 ≤ Real.exp (rate * c) * (y' c + rate * (y c - base)) :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) (hineq c (le_of_lt hc_mem.1))
      have hslope_ge : 0 ≤ (g t - g 0) / (t - 0) := by linarith
      have hmul := mul_nonneg hslope_ge (le_of_lt hlt)
      have hdiv : (g t - g 0) / (t - 0) * t = g t - g 0 := by
        rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt hlt)]
      linarith
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
  have hnn : 0 ≤ Real.exp (rate * t) * (y t - base) := by linarith
  have hsub : 0 ≤ y t - base := nonneg_of_mul_nonneg_right hnn (Real.exp_pos _)
  linarith

/-- Integrating-factor strict-positivity lemma: if y'(s) + rate * y(s) > 0 for all s >= 0
    and y(0) >= 0, then y(t) > 0 for all t > 0. -/
private lemma gronwall_strict_pos_of_nonneg {y y' : ℝ → ℝ} {rate : ℝ}
    (hderiv : ∀ s, HasDerivAt y (y' s) s)
    (hy0 : 0 ≤ y 0)
    (hineq : ∀ s, 0 ≤ s → 0 < y' s + rate * y s) :
    ∀ t, 0 < t → 0 < y t := by
  intro t ht
  let g : ℝ → ℝ := fun s => Real.exp (rate * s) * y s
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (rate * s) * (y' s + rate * y s)) s := by
    intro s
    have he : HasDerivAt (fun x : ℝ => Real.exp (rate * x)) (Real.exp (rate * s) * rate) s := by
      have hl : HasDerivAt (fun x : ℝ => rate * x) rate s := by
        simpa using (hasDerivAt_id s).const_mul rate
      exact hl.exp
    have hmul : HasDerivAt g ((Real.exp (rate * s) * rate) * y s + Real.exp (rate * s) * y' s) s :=
      he.mul (hderiv s)
    convert hmul using 1
    ring
  obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g ht
    (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
  rw [(hg_deriv c).deriv] at hc
  have hderiv_pos : 0 < Real.exp (rate * c) * (y' c + rate * y c) :=
    mul_pos (Real.exp_pos _) (hineq c (le_of_lt hc_mem.1))
  have hslope_pos : 0 < (g t - g 0) / (t - 0) := by linarith
  have hmul := mul_pos hslope_pos ht
  have hdiv : (g t - g 0) / (t - 0) * t = g t - g 0 := by
    rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt ht)]
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hdiv hmul
  have hgt_pos : 0 < Real.exp (rate * t) * y t := by linarith
  exact pos_of_mul_pos_right hgt_pos (le_of_lt (Real.exp_pos _))

/-- Elementary sharp log(1 - t) bounds for t in [0, 1):
    -t - t^2 / (2 * (1 - t)) <= log (1 - t) <= -t - t^2 / 2. -/
private lemma log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -t - t ^ 2 / (2 * (1 - t)) ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ -t - t ^ 2 / 2 := by
  constructor
  · let k : ℝ → ℝ := fun s => Real.log (1 - s) + s + s ^ 2 / (2 * (1 - s))
    have hk_deriv : ∀ s, s < 1 → HasDerivAt k (s ^ 2 / (2 * (1 - s) ^ 2)) s := by
      intro s hs
      have h1s : 1 - s ≠ 0 := by linarith
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := hsub.log h1s
      have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hden : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) s := by
        simpa using hsub.const_mul (2 : ℝ)
      have hq := hnum.div hden (by linarith)
      have hall : HasDerivAt k
          ((-1 / (1 - s) + 1) + (2 * s * (2 * (1 - s)) - s ^ 2 * (-2)) / (2 * (1 - s)) ^ 2) s :=
        (hlog.add (hasDerivAt_id s)).add hq
      convert hall using 1
      field_simp [h1s]
      ring
    have hk0 : k 0 = 0 := by simp [k]
    have hkt : 0 ≤ k t := by
      by_cases h0 : t = 0
      · rw [h0, hk0]
      · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope k hpos
          (fun x hx => (hk_deriv x (lt_of_le_of_lt hx.2 ht1)).continuousAt.continuousWithinAt)
          (fun x hx => (hk_deriv x (lt_trans hx.2 ht1)).differentiableAt.differentiableWithinAt)
        rw [(hk_deriv c (lt_trans hc_mem.2 ht1)).deriv] at hc
        have hnn : 0 ≤ c ^ 2 / (2 * (1 - c) ^ 2) := by positivity
        have hslope : 0 ≤ (k t - k 0) / (t - 0) := by linarith
        have hmul := mul_nonneg hslope (le_of_lt hpos)
        have hdiv : (k t - k 0) / (t - 0) * t = k t - k 0 := by
          rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt hpos)]
        linarith [hk0]
    simp only [k] at hkt
    linarith
  · let h : ℝ → ℝ := fun s => Real.log (1 - s) + s + s ^ 2 / 2
    have hh_deriv : ∀ s, s < 1 → HasDerivAt h (-(s ^ 2 / (1 - s))) s := by
      intro s hs
      have h1s : 1 - s ≠ 0 := by linarith
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := hsub.log h1s
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * s / 2) s := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        exact h2.div_const 2
      have hall : HasDerivAt h ((-1 / (1 - s) + 1) + 2 * s / 2) s :=
        (hlog.add (hasDerivAt_id s)).add hsq
      convert hall using 1
      field_simp [h1s]
      ring
    have hh0 : h 0 = 0 := by simp [h]
    have hht : h t ≤ 0 := by
      by_cases h0 : t = 0
      · rw [h0, hh0]
      · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope h hpos
          (fun x hx => (hh_deriv x (lt_of_le_of_lt hx.2 ht1)).continuousAt.continuousWithinAt)
          (fun x hx => (hh_deriv x (lt_trans hx.2 ht1)).differentiableAt.differentiableWithinAt)
        rw [(hh_deriv c (lt_trans hc_mem.2 ht1)).deriv] at hc
        have h1c : 0 < 1 - c := by linarith [hc_mem.2]
        have hnp : -(c ^ 2 / (1 - c)) ≤ 0 := by
          have : 0 ≤ c ^ 2 / (1 - c) := by positivity
          linarith
        have hslope : (h t - h 0) / (t - 0) ≤ 0 := by linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hpos)
        have hdiv : (h t - h 0) / (t - 0) * t = h t - h 0 := by
          rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt hpos)]
        linarith [hh0]
    simp only [h] at hht
    linarith

/-- Exact algebraic rewrite: alpha * log (exp (E / alpha) - 1) = E + alpha * log (1 - exp (-E / alpha)). -/
private lemma log_exp_sub_one_eq {alpha E : ℝ} (halpha : 0 < alpha) (hE : 0 < E) :
    alpha * Real.log (Real.exp (E / alpha) - 1) =
      E + alpha * Real.log (1 - Real.exp (-E / alpha)) := by
  have hfac : Real.exp (E / alpha) - 1 = Real.exp (E / alpha) * (1 - Real.exp (-E / alpha)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have hzero : E / alpha + -E / alpha = 0 := by ring
    rw [hzero, Real.exp_zero]
  have h1m_pos : 0 < 1 - Real.exp (-E / alpha) := by
    have : Real.exp (-E / alpha) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hE) halpha)
    linarith
  rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt h1m_pos), Real.log_exp]
  field_simp [ne_of_gt halpha]

/-- Monotonicity of uEq on [0, inf). -/
private lemma uEq_mono (P : TMParams) {E1 E2 : ℝ} (h1 : 0 ≤ E1) (hle : E1 ≤ E2) :
    uEq P E1 ≤ uEq P E2 := by
  simp only [uEq]
  have hU := P.hU_pos
  have hF := P.htauF
  have h2 : 0 ≤ E2 := le_trans h1 hle
  have hd1 : 0 < 1 + P.U * P.tauF * E1 := by positivity
  have hd2 : 0 < 1 + P.U * P.tauF * E2 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : P.U * (1 + P.tauF * E2) * (1 + P.U * P.tauF * E1) -
      P.U * (1 + P.tauF * E1) * (1 + P.U * P.tauF * E2) =
      P.U * (1 - P.U) * P.tauF * (E2 - E1) := by ring
  have hnn : 0 ≤ P.U * (1 - P.U) * P.tauF * (E2 - E1) := by
    have h1U : 0 < 1 - P.U := by linarith [P.hU_lt_one]
    have hE : 0 ≤ E2 - E1 := by linarith
    positivity
  linarith

/-- Monotonicity of recDrive on [0, inf). -/
private lemma recDrive_mono (P : TMParams) {E1 E2 : ℝ} (h1 : 0 ≤ E1) (hle : E1 ≤ E2) :
    recDrive P E1 ≤ recDrive P E2 := by
  have hU := P.hU_pos
  have hF := P.htauF
  have hD := P.htauD
  have hu1_pos : 0 < uEq P E1 := by
    simp only [uEq]
    positivity
  have hu_le : uEq P E1 ≤ uEq P E2 := uEq_mono P h1 hle
  have hq_le : uEq P E1 * E1 ≤ uEq P E2 * E2 :=
    mul_le_mul hu_le hle h1 (le_trans (le_of_lt hu1_pos) hu_le)
  have hq1_nn : 0 ≤ uEq P E1 * E1 := mul_nonneg (le_of_lt hu1_pos) h1
  have hq2_nn : 0 ≤ uEq P E2 * E2 := le_trans hq1_nn hq_le
  have hd1 : 0 < 1 + P.tauD * (uEq P E1 * E1) := by positivity
  have hd2 : 0 < 1 + P.tauD * (uEq P E2 * E2) := by positivity
  have hrew : ∀ E, recDrive P E = P.J * (uEq P E * E) / (1 + P.tauD * (uEq P E * E)) := by
    intro E; simp only [recDrive, xEq]; ring
  rw [hrew E1, hrew E2, div_le_div_iff₀ hd1 hd2]
  have hdiff : P.J * (uEq P E2 * E2) * (1 + P.tauD * (uEq P E1 * E1)) -
      P.J * (uEq P E1 * E1) * (1 + P.tauD * (uEq P E2 * E2)) =
      P.J * (uEq P E2 * E2 - uEq P E1 * E1) := by ring
  have hnn : 0 ≤ P.J * (uEq P E2 * E2 - uEq P E1 * E1) :=
    mul_nonneg (le_of_lt P.hJ) (by linarith)
  linarith

/-! ### Main Formalized Theorems -/

/-- Solution 1 (Smooth Rectifying Gain Function `g(z) = alpha * log (1 + exp (z / alpha))`):
    Proves strict positivity, softplus rectifier bounds `max(0, z) < g(z) <= max(0, z) + alpha * log 2`,
    exact derivative `g'(z) = 1 / (1 + exp (-z / alpha)) in (0, 1)`, strict monotonicity, and the
    exact equilibrium inverse identity `E = g(z) -> z = alpha * log(exp(E/alpha) - 1) ∧ g'(z) = 1 - exp(-E/alpha)`. -/
theorem solution_gain_properties {alpha : ℝ} (halpha : 0 < alpha) :
    (∀ z, 0 < gain alpha z ∧ z < gain alpha z) ∧
    (∀ z, gain alpha z - z = gain alpha (-z) ∧ gain alpha z ≤ max 0 z + alpha * Real.log 2) ∧
    (∀ z, HasDerivAt (gain alpha) (gainDeriv alpha z) z ∧
      0 < gainDeriv alpha z ∧ gainDeriv alpha z < 1) ∧
    StrictMono (gain alpha) ∧
    (∀ E z, E = gain alpha z →
      0 < E ∧
      z = alpha * Real.log (Real.exp (E / alpha) - 1) ∧
      gainDeriv alpha z = 1 - Real.exp (-E / alpha)) := by
  have hane : alpha ≠ 0 := ne_of_gt halpha
  have hsym : ∀ z, gain alpha z - z = gain alpha (-z) := by
    intro z
    simp only [gain]
    have h1 : 1 + Real.exp (z / alpha) = Real.exp (z / alpha) * (1 + Real.exp (-z / alpha)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      have hzero : z / alpha + -z / alpha = 0 := by ring
      rw [hzero, Real.exp_zero]
      ring
    have hpos : 0 < 1 + Real.exp (-z / alpha) := by positivity
    rw [h1, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hpos), Real.log_exp]
    field_simp [hane]
    ring
  have hpos_gt : ∀ z, 0 < gain alpha z ∧ z < gain alpha z := by
    intro z
    have hgpos : ∀ w, 0 < gain alpha w := by
      intro w
      simp only [gain]
      have hgt1 : 1 < 1 + Real.exp (w / alpha) := by linarith [Real.exp_pos (w / alpha)]
      exact mul_pos halpha (Real.log_pos hgt1)
    refine ⟨hgpos z, ?_⟩
    have := hgpos (-z)
    linarith [hsym z]
  have hderiv_all : ∀ z, HasDerivAt (gain alpha) (gainDeriv alpha z) z ∧
      0 < gainDeriv alpha z ∧ gainDeriv alpha z < 1 := by
    intro z
    have hd : HasDerivAt (gain alpha) (gainDeriv alpha z) z := by
      have hdiv : HasDerivAt (fun w : ℝ => w / alpha) (1 / alpha) z := by
        simpa using (hasDerivAt_id z).div_const alpha
      have hexp : HasDerivAt (fun w : ℝ => Real.exp (w / alpha)) (Real.exp (z / alpha) * (1 / alpha)) z :=
        hdiv.exp
      have hadd : HasDerivAt (fun w : ℝ => 1 + Real.exp (w / alpha))
          (Real.exp (z / alpha) * (1 / alpha)) z := hexp.const_add (1 : ℝ)
      have hlog := hadd.log (by positivity)
      have hmul : HasDerivAt (gain alpha)
          (alpha * (Real.exp (z / alpha) * (1 / alpha) / (1 + Real.exp (z / alpha)))) z :=
        hlog.const_mul alpha
      convert hmul using 1
      simp only [gainDeriv]
      have hexp_inv : Real.exp (-z / alpha) = (Real.exp (z / alpha))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      rw [hexp_inv]
      have hene : Real.exp (z / alpha) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h1e : 1 + Real.exp (z / alpha) ≠ 0 := by positivity
      have h1ei : 1 + (Real.exp (z / alpha))⁻¹ ≠ 0 := by positivity
      field_simp [hane, hene, h1e, h1ei]
      ring
    refine ⟨hd, ?_, ?_⟩
    · simp only [gainDeriv]; positivity
    · simp only [gainDeriv]
      rw [div_lt_one (by positivity)]
      linarith [Real.exp_pos (-z / alpha)]
  refine ⟨hpos_gt, ?_, hderiv_all, ?_, ?_⟩
  · intro z
    refine ⟨hsym z, ?_⟩
    by_cases hz : 0 ≤ z
    · rw [max_eq_right hz]
      have hle1 : Real.exp (-z / alpha) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt halpha))
      have hlog : Real.log (1 + Real.exp (-z / alpha)) ≤ Real.log 2 :=
        Real.log_le_log (by positivity) (by linarith)
      have hmul : gain alpha (-z) ≤ alpha * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt halpha)
      linarith [hsym z]
    · push Not at hz
      rw [max_eq_left (le_of_lt hz)]
      have hle1 : Real.exp (z / alpha) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_lt hz) (le_of_lt halpha))
      have hlog : Real.log (1 + Real.exp (z / alpha)) ≤ Real.log 2 :=
        Real.log_le_log (by positivity) (by linarith)
      have hmul : gain alpha z ≤ alpha * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt halpha)
      linarith
  · exact strictMono_of_deriv_pos fun z => by
      rw [(hderiv_all z).1.deriv]
      exact (hderiv_all z).2.1
  · intro E z hE
    have hEpos : 0 < E := by rw [hE]; exact (hpos_gt z).1
    have hlog_eq : Real.log (1 + Real.exp (z / alpha)) = E / alpha := by
      simp only [gain] at hE
      field_simp [hane]
      linarith
    have hexp_eq : 1 + Real.exp (z / alpha) = Real.exp (E / alpha) := by
      rw [← hlog_eq, Real.exp_log (by positivity)]
    have hexp_sub : Real.exp (z / alpha) = Real.exp (E / alpha) - 1 := by linarith
    have hz_eq : z = alpha * Real.log (Real.exp (E / alpha) - 1) := by
      rw [← hexp_sub, Real.log_exp]
      field_simp [hane]
    have hgp_eq : gainDeriv alpha z = 1 - Real.exp (-E / alpha) := by
      simp only [gainDeriv]
      have hexp_neg_z : Real.exp (-z / alpha) = (Real.exp (z / alpha))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      have hexp_neg_E : Real.exp (-E / alpha) = (Real.exp (E / alpha))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      rw [hexp_neg_z, hexp_neg_E, hexp_sub]
      have heE : Real.exp (E / alpha) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have heZ : Real.exp (E / alpha) - 1 ≠ 0 := by
        rw [← hexp_sub]; exact ne_of_gt (Real.exp_pos _)
      field_simp [heE, heZ]
      ring
    exact ⟨hEpos, hz_eq, hgp_eq⟩

/-- Solution 2 (Biophysical Invariant Domain and Global Dissipativity of the 3D TM Flow):
    Part A proves all five Nagumo boundary signs of the vector field `(tmRHS_E, tmRHS_x, tmRHS_u)`.
    Part B proves that EVERY differentiable trajectory `(E(t), x(t), u(t))` starting in
    `E(0) >= 0, x(0) in (0, 1], u(0) in [U, 1)` stays strictly inside `{E > 0, x in (0, 1], u in [U, 1)}`
    for all `t > 0`, and satisfies the global dissipativity absorbing-ball bound
      `tau * E(t) + J * x(t) <= (tau * E(0) + J * x(0)) * exp(-gamma * t) + (C / gamma) * (1 - exp(-gamma * t))`
    with `gamma = min(1/tau, 1/tauD)` and `C = J/tauD + max(0, I0) + alpha * log 2`,
    proving synaptic depression prevents finite-time blowup even for arbitrarily strong `J > 1`. -/
theorem solution_domain_invariance_and_dissipativity (P : TMParams) (I0 : ℝ) :
    (∀ x u, 0 < tmRHS_E P I0 0 x u) ∧
    (∀ E u, tmRHS_x P E 0 u = 1 / P.tauD ∧ 0 < tmRHS_x P E 0 u) ∧
    (∀ E u, 0 < E → 0 < u → tmRHS_x P E 1 u < 0) ∧
    (∀ E, 0 < E → 0 < tmRHS_u P E P.U) ∧
    (∀ E, tmRHS_u P E 1 = -(1 - P.U) / P.tauF ∧ tmRHS_u P E 1 < 0) ∧
    (∀ (E x u : ℝ → ℝ),
      (∀ s, HasDerivAt E (tmRHS_E P I0 (E s) (x s) (u s)) s) →
      (∀ s, HasDerivAt x (tmRHS_x P (E s) (x s) (u s)) s) →
      (∀ s, HasDerivAt u (tmRHS_u P (E s) (u s)) s) →
      0 ≤ E 0 → 0 < x 0 → x 0 ≤ 1 → P.U ≤ u 0 → u 0 < 1 →
      (∀ t, 0 < t → 0 < E t) ∧
      (∀ t, 0 ≤ t → 0 < x t ∧ x t ≤ 1 ∧ P.U ≤ u t ∧ u t < 1) ∧
      (let gamma := min (1 / P.tau) (1 / P.tauD)
       let C := P.J / P.tauD + max 0 I0 + P.alpha * Real.log 2
       ∀ t, 0 ≤ t →
         P.tau * E t + P.J * x t ≤
           (P.tau * E 0 + P.J * x 0) * Real.exp (-gamma * t) +
           (C / gamma) * (1 - Real.exp (-gamma * t)))) := by
  have hgain := solution_gain_properties P.halpha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x u
    simp only [tmRHS_E, neg_zero, zero_add]
    exact div_pos (hgain.1 _).1 P.htau
  · intro E u
    refine ⟨?_, ?_⟩
    · simp only [tmRHS_x, sub_zero, mul_zero, sub_zero]
    · simp only [tmRHS_x, sub_zero, mul_zero]
      exact div_pos one_pos P.htauD
  · intro E u hE hu
    simp only [tmRHS_x, sub_self, zero_div, zero_sub, mul_one]
    have : 0 < u * E := mul_pos hu hE
    linarith
  · intro E hE
    simp only [tmRHS_u, sub_self, zero_div, sub_zero]
    have h1U : 0 < 1 - P.U := by linarith [P.hU_lt_one]
    have hU := P.hU_pos
    positivity
  · intro E
    simp only [tmRHS_u, sub_self, mul_zero, zero_sub]
    have heq : -((1 - P.U) / P.tauF) = -(1 - P.U) / P.tauF := by ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hnum : -(1 - P.U) < 0 := by linarith [P.hU_lt_one]
    exact div_neg_of_neg_of_pos hnum P.htauF
  · intro E x u hE_ode hx_ode hu_ode hE0 hx0_pos hx0_le hu0_ge hu0_lt
    -- Step 1: E(t) > 0 for all t > 0 via integrating factor e^{t/tau} E(t)
    have hE_pos : ∀ t, 0 < t → 0 < E t := by
      refine gronwall_strict_pos_of_nonneg hE_ode hE0 (rate := 1 / P.tau) fun s _ => ?_
      simp only [tmRHS_E]
      have heq : (-E s + gain P.alpha (P.J * u s * x s * E s + I0)) / P.tau + 1 / P.tau * E s =
          gain P.alpha (P.J * u s * x s * E s + I0) / P.tau := by
        field_simp [ne_of_gt P.htau]
        ring
      rw [heq]
      exact div_pos (hgain.1 _).1 P.htau
    have hE_nn : ∀ t, 0 ≤ t → 0 ≤ E t := by
      intro t ht
      by_cases ht0 : t = 0
      · rw [ht0]; exact hE0
      · exact le_of_lt (hE_pos t (lt_of_le_of_ne ht (Ne.symm ht0)))
    -- Step 2: x(t) > 0 for all t >= 0 via barrier_strict_pos
    have hx_pos : ∀ t, 0 ≤ t → 0 < x t := by
      refine barrier_strict_pos hx_ode hx0_pos fun s _ hxs => ?_
      simp only [tmRHS_x, hxs, sub_zero, mul_zero]
      exact div_pos one_pos P.htauD
    -- Step 3: u(t) < 1 for all t >= 0 via barrier_strict_pos applied to f(t) = 1 - u(t)
    have hu_lt : ∀ t, 0 ≤ t → u t < 1 := by
      have h1u : ∀ t, 0 ≤ t → 0 < 1 - u t := by
        refine barrier_strict_pos
          (f := fun s => 1 - u s)
          (f' := fun s => -tmRHS_u P (E s) (u s))
          (fun s => (hu_ode s).const_sub (1 : ℝ))
          (by linarith)
          (fun s _ h0 => ?_)
        have hus : u s = 1 := by linarith
        simp only [tmRHS_u, hus, sub_self, mul_zero, zero_sub, neg_neg]
        exact div_pos (by linarith [P.hU_lt_one]) P.htauF
      intro t ht
      linarith [h1u t ht]
    -- Step 4: u(t) >= U for all t >= 0 via integrating factor e^{t/tauF} (u(t) - U)
    have hu_ge : ∀ t, 0 ≤ t → P.U ≤ u t := by
      refine gronwall_lower_invariant hu_ode hu0_ge (rate := 1 / P.tauF) fun s hs => ?_
      simp only [tmRHS_u]
      have heq : P.U * E s * (1 - u s) - (u s - P.U) / P.tauF + 1 / P.tauF * (u s - P.U) =
          P.U * E s * (1 - u s) := by ring
      rw [heq]
      have hEs := hE_nn s hs
      have h1u : 0 ≤ 1 - u s := by linarith [hu_lt s hs]
      have hU := P.hU_pos
      positivity
    -- Step 5: x(t) <= 1 for all t >= 0 via integrating factor e^{t/tauD} (1 - x(t))
    have hx_le : ∀ t, 0 ≤ t → x t ≤ 1 := by
      have h1x : ∀ t, 0 ≤ t → 0 ≤ 1 - x t := by
        refine gronwall_lower_invariant
          (y := fun s => 1 - x s)
          (y' := fun s => -tmRHS_x P (E s) (x s) (u s))
          (base := 0) (rate := 1 / P.tauD)
          (fun s => (hx_ode s).const_sub (1 : ℝ))
          (by linarith)
          (fun s hs => ?_)
        simp only [tmRHS_x, sub_zero]
        have heq : -((1 - x s) / P.tauD - u s * E s * x s) + 1 / P.tauD * (1 - x s) =
            u s * E s * x s := by ring
        rw [heq]
        have hu_nn : 0 ≤ u s := le_trans (le_of_lt P.hU_pos) (hu_ge s hs)
        have hEs := hE_nn s hs
        have hxs := le_of_lt (hx_pos s hs)
        positivity
      intro t ht
      linarith [h1x t ht]
    refine ⟨hE_pos, fun t ht => ⟨hx_pos t ht, hx_le t ht, hu_ge t ht, hu_lt t ht⟩, ?_⟩
    -- Step 6: Global dissipativity bound via V(t) = tau * E(t) + J * x(t)
    dsimp only
    set gamma := min (1 / P.tau) (1 / P.tauD)
    set C := P.J / P.tauD + max 0 I0 + P.alpha * Real.log 2
    have hgamma_pos : 0 < gamma := lt_min (div_pos one_pos P.htau) (div_pos one_pos P.htauD)
    let V : ℝ → ℝ := fun s => P.tau * E s + P.J * x s
    let V' : ℝ → ℝ := fun s =>
      P.tau * tmRHS_E P I0 (E s) (x s) (u s) + P.J * tmRHS_x P (E s) (x s) (u s)
    have hV_deriv : ∀ s, HasDerivAt V (V' s) s := fun s =>
      ((hE_ode s).const_mul P.tau).add ((hx_ode s).const_mul P.J)
    refine gronwall_linear_upper hgamma_pos hV_deriv (fun s hs => ?_)
    have hV'_eq : V' s = -E s + gain P.alpha (P.J * u s * x s * E s + I0) +
        P.J / P.tauD * (1 - x s) - P.J * u s * x s * E s := by
      simp only [V', tmRHS_E, tmRHS_x]
      field_simp [ne_of_gt P.htau, ne_of_gt P.htauD]
      ring
    have hjuxE_nn : 0 ≤ P.J * u s * x s * E s := by
      have hu_nn : 0 ≤ u s := le_trans (le_of_lt P.hU_pos) (hu_ge s hs)
      have hx_nn : 0 ≤ x s := le_of_lt (hx_pos s hs)
      have hE_s := hE_nn s hs
      have hJ := P.hJ
      positivity
    have hmax_le : max 0 (P.J * u s * x s * E s + I0) ≤ P.J * u s * x s * E s + max 0 I0 := by
      apply max_le
      · linarith [le_max_left (0 : ℝ) I0]
      · linarith [le_max_right (0 : ℝ) I0]
    have hg_le : gain P.alpha (P.J * u s * x s * E s + I0) ≤
        P.J * u s * x s * E s + max 0 I0 + P.alpha * Real.log 2 := by
      linarith [(hgain.2.1 (P.J * u s * x s * E s + I0)).2]
    have hgam1 : gamma ≤ 1 / P.tau := min_le_left _ _
    have hgam2 : gamma ≤ 1 / P.tauD := min_le_right _ _
    have htauE_nn : 0 ≤ P.tau * E s := mul_nonneg (le_of_lt P.htau) (hE_nn s hs)
    have hJx_nn : 0 ≤ P.J * x s := mul_nonneg (le_of_lt P.hJ) (le_of_lt (hx_pos s hs))
    have hd1 : gamma * (P.tau * E s) ≤ E s := by
      calc gamma * (P.tau * E s) ≤ (1 / P.tau) * (P.tau * E s) :=
            mul_le_mul_of_nonneg_right hgam1 htauE_nn
        _ = E s := by field_simp [ne_of_gt P.htau]
    have hd2 : gamma * (P.J * x s) ≤ P.J / P.tauD * x s := by
      calc gamma * (P.J * x s) ≤ (1 / P.tauD) * (P.J * x s) :=
            mul_le_mul_of_nonneg_right hgam2 hJx_nn
        _ = P.J / P.tauD * x s := by ring
    change V' s ≤ C - gamma * (P.tau * E s + P.J * x s)
    simp only [C]
    linarith [hV'_eq, hg_le, hd1, hd2]

/-- Solution 3 (Exact 1D Equilibrium Reduction, Universal Firing-Rate Bounds,
    Excitation-Inhibition Balance Theorem, and Weak-Coupling Uniqueness):
    1. Exact equivalence `isEquilibrium P I0 E x u <-> E > 0 ∧ u = uEq P E ∧ x = xEq P E ∧ I0 = I0Eq P E`.
    2. Interior steady-state bounds `U < uEq E < 1`, `0 < xEq E < 1`, `0 < recDrive E < J / tauD`,
       and universal equilibrium bounds `gain alpha I0 < E < gain alpha (J / tauD + I0)`.
    3. Exact derivatives `HasDerivAt (recDrive P) (dRecDrive P E) E` and `HasDerivAt (I0Eq P) (dI0Eq P E) E`,
       with `0 < dRecDrive P E < P.J` for all `E > 0`.
    4. Exact excitation-inhibition balance ratio identity for inhibitory input `I0 < 0`
       (Cortes et al. 2013, p. 5): `eiBalanceRatio = 1 + alpha * log(exp(E/alpha) - 1) / |I0|`,
       so `eiBalanceRatio > 1 <-> E > alpha * log 2`.
    5. Weak-coupling uniqueness: if `P.J <= 1`, then `0 < dI0Eq P E` for all `E > 0`, so the
       3D TM model has at most one equilibrium for every `I0 in R` (no saddle-node bistability). -/
theorem solution_equilibrium_reduction_and_ei_balance (P : TMParams) :
    (∀ I0 E x u, isEquilibrium P I0 E x u ↔
      0 < E ∧ u = uEq P E ∧ x = xEq P E ∧ I0 = I0Eq P E) ∧
    (∀ E, 0 < E →
      P.U < uEq P E ∧ uEq P E < 1 ∧
      0 < xEq P E ∧ xEq P E < 1 ∧
      0 < recDrive P E ∧ recDrive P E < P.J / P.tauD) ∧
    (∀ I0 E x u, isEquilibrium P I0 E x u →
      gain P.alpha I0 < E ∧ E < gain P.alpha (P.J / P.tauD + I0)) ∧
    (∀ E, 0 < E →
      HasDerivAt (recDrive P) (dRecDrive P E) E ∧
      HasDerivAt (I0Eq P) (dI0Eq P E) E ∧
      0 < dRecDrive P E ∧ dRecDrive P E < P.J) ∧
    (∀ I0 E x u, isEquilibrium P I0 E x u → I0 < 0 →
      eiBalanceRatio P I0 E x u = 1 + P.alpha * Real.log (Real.exp (E / P.alpha) - 1) / |I0| ∧
      (1 < eiBalanceRatio P I0 E x u ↔ P.alpha * Real.log 2 < E)) ∧
    (P.J ≤ 1 → ∀ I0 E1 x1 u1 E2 x2 u2,
      isEquilibrium P I0 E1 x1 u1 → isEquilibrium P I0 E2 x2 u2 →
      E1 = E2 ∧ x1 = x2 ∧ u1 = u2) := by
  have hgain := solution_gain_properties P.halpha
  have htau_ne : P.tau ≠ 0 := ne_of_gt P.htau
  have htauD_ne : P.tauD ≠ 0 := ne_of_gt P.htauD
  have htauF_ne : P.tauF ≠ 0 := ne_of_gt P.htauF
  have halpha_ne : P.alpha ≠ 0 := ne_of_gt P.halpha
  have hU := P.hU_pos
  have hF := P.htauF
  have hD := P.htauD
  have hJ := P.hJ
  have hbounds : ∀ E, 0 < E →
      P.U < uEq P E ∧ uEq P E < 1 ∧
      0 < xEq P E ∧ xEq P E < 1 ∧
      0 < recDrive P E ∧ recDrive P E < P.J / P.tauD := by
    intro E hE
    have hden_u : 0 < 1 + P.U * P.tauF * E := by positivity
    have h1U : 0 < 1 - P.U := by linarith [P.hU_lt_one]
    have hu_gt : P.U < uEq P E := by
      simp only [uEq]
      rw [lt_div_iff₀ hden_u]
      have hdiff : P.U * (1 + P.tauF * E) - P.U * (1 + P.U * P.tauF * E) =
          P.U * (1 - P.U) * P.tauF * E := by ring
      have hpos : 0 < P.U * (1 - P.U) * P.tauF * E := by positivity
      linarith
    have hu_lt : uEq P E < 1 := by
      simp only [uEq]
      rw [div_lt_one hden_u]
      have hdiff : (1 + P.U * P.tauF * E) - P.U * (1 + P.tauF * E) = 1 - P.U := by ring
      linarith
    have hu_pos : 0 < uEq P E := lt_trans P.hU_pos hu_gt
    have hden_x : 0 < 1 + P.tauD * uEq P E * E := by positivity
    have hx_pos : 0 < xEq P E := div_pos one_pos hden_x
    have hx_lt : xEq P E < 1 := by
      simp only [xEq]
      rw [div_lt_one hden_x]
      have : 0 < P.tauD * uEq P E * E := by positivity
      linarith
    have hrec_pos : 0 < recDrive P E := by
      simp only [recDrive]; positivity
    have hrec_lt : recDrive P E < P.J / P.tauD := by
      simp only [recDrive, xEq]
      have hrew : P.J * uEq P E * (1 / (1 + P.tauD * uEq P E * E)) * E =
          P.J * (uEq P E * E) / (1 + P.tauD * uEq P E * E) := by ring
      rw [hrew, div_lt_div_iff₀ hden_x P.htauD]
      have hdiff : P.J * (1 + P.tauD * uEq P E * E) - P.J * (uEq P E * E) * P.tauD = P.J := by ring
      linarith
    exact ⟨hu_gt, hu_lt, hx_pos, hx_lt, hrec_pos, hrec_lt⟩
  have heq_iff : ∀ I0 E x u, isEquilibrium P I0 E x u ↔
      0 < E ∧ u = uEq P E ∧ x = xEq P E ∧ I0 = I0Eq P E := by
    intro I0 E x u
    constructor
    · rintro ⟨hE_eq, hx_eq, hu_eq⟩
      simp only [tmRHS_E, div_eq_zero_iff, htau_ne, or_false] at hE_eq
      have hEg : E = gain P.alpha (P.J * u * x * E + I0) := by linarith
      obtain ⟨hEpos, hz_eq, _⟩ := hgain.2.2.2.2 E (P.J * u * x * E + I0) hEg
      have hden_u_pos : 0 < 1 + P.U * P.tauF * E := by positivity
      have hden_u : 1 + P.U * P.tauF * E ≠ 0 := ne_of_gt hden_u_pos
      have hu_val : u = uEq P E := by
        simp only [tmRHS_u] at hu_eq
        simp only [uEq]
        have hlin : u * (1 + P.U * P.tauF * E) = P.U * (1 + P.tauF * E) := by
          have := congrArg (· * P.tauF) hu_eq
          field_simp [htauF_ne] at this
          linarith
        exact eq_div_of_mul_eq hden_u hlin
      have hu_pos : 0 < u := by rw [hu_val]; exact lt_trans P.hU_pos (hbounds E hEpos).1
      have hden_x_pos : 0 < 1 + P.tauD * u * E := by positivity
      have hden_x : 1 + P.tauD * u * E ≠ 0 := ne_of_gt hden_x_pos
      have hx_val : x = xEq P E := by
        simp only [tmRHS_x] at hx_eq
        simp only [xEq, ← hu_val]
        have hlin : x * (1 + P.tauD * u * E) = 1 := by
          have := congrArg (· * P.tauD) hx_eq
          field_simp [htauD_ne] at this
          linarith
        exact eq_div_of_mul_eq hden_x hlin
      have hI0_val : I0 = I0Eq P E := by
        simp only [I0Eq, recDrive, ← hu_val, ← hx_val]
        linarith
      exact ⟨hEpos, hu_val, hx_val, hI0_val⟩
    · rintro ⟨hEpos, hu_val, hx_val, hI0_val⟩
      have hden_u_pos : 0 < 1 + P.U * P.tauF * E := by positivity
      have hden_u : 1 + P.U * P.tauF * E ≠ 0 := ne_of_gt hden_u_pos
      have hu_pos : 0 < uEq P E := lt_trans P.hU_pos (hbounds E hEpos).1
      have hden_x_pos : 0 < 1 + P.tauD * uEq P E * E := by positivity
      have hden_x : 1 + P.tauD * uEq P E * E ≠ 0 := ne_of_gt hden_x_pos
      refine ⟨?_, ?_, ?_⟩
      · simp only [tmRHS_E, hu_val, hx_val, hI0_val, I0Eq, recDrive, gain]
        have harg : (P.J * uEq P E * xEq P E * E +
            (P.alpha * Real.log (Real.exp (E / P.alpha) - 1) - P.J * uEq P E * xEq P E * E)) / P.alpha =
            Real.log (Real.exp (E / P.alpha) - 1) := by
          field_simp [halpha_ne]
          ring
        rw [harg]
        have hexp_gt : 0 < Real.exp (E / P.alpha) - 1 := by
          have : 1 < Real.exp (E / P.alpha) := Real.one_lt_exp_iff.mpr (div_pos hEpos P.halpha)
          linarith
        rw [Real.exp_log hexp_gt]
        have h1add : 1 + (Real.exp (E / P.alpha) - 1) = Real.exp (E / P.alpha) := by ring
        rw [h1add, Real.log_exp]
        field_simp [halpha_ne, htau_ne]
        ring
      · simp only [tmRHS_x, hu_val, hx_val, xEq]
        field_simp [htauD_ne, hden_x]
        ring
      · simp only [tmRHS_u, hu_val, uEq]
        field_simp [htauF_ne, hden_u]
        ring
  have hderivs : ∀ E, 0 < E →
      HasDerivAt (recDrive P) (dRecDrive P E) E ∧
      HasDerivAt (I0Eq P) (dI0Eq P E) E ∧
      0 < dRecDrive P E ∧ dRecDrive P E < P.J := by
    intro E hE
    have hden_u_pos : 0 < 1 + P.U * P.tauF * E := by positivity
    have hden_u_ne : 1 + P.U * P.tauF * E ≠ 0 := ne_of_gt hden_u_pos
    have hu_pos : 0 < uEq P E := lt_trans P.hU_pos (hbounds E hE).1
    have hden_x_pos : 0 < 1 + P.tauD * (uEq P E * E) := by positivity
    have hden_x_ne : 1 + P.tauD * (uEq P E * E) ≠ 0 := ne_of_gt hden_x_pos
    let q : ℝ → ℝ := fun e => uEq P e * e
    have hq_deriv : HasDerivAt q (1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2) E := by
      have h1 : HasDerivAt (fun e : ℝ => 1 + P.tauF * e) P.tauF E := by
        have hmul : HasDerivAt (fun e : ℝ => P.tauF * e) P.tauF E := by
          simpa using (hasDerivAt_id E).const_mul P.tauF
        exact hmul.const_add (1 : ℝ)
      have hnum : HasDerivAt (fun e : ℝ => P.U * (1 + P.tauF * e) * e)
          (P.U * P.tauF * E + P.U * (1 + P.tauF * E) * 1) E :=
        (h1.const_mul P.U).fun_mul (hasDerivAt_id E)
      have hden : HasDerivAt (fun e : ℝ => 1 + P.U * P.tauF * e) (P.U * P.tauF) E := by
        have hmul : HasDerivAt (fun e : ℝ => P.U * P.tauF * e) (P.U * P.tauF) E := by
          simpa using (hasDerivAt_id E).const_mul (P.U * P.tauF)
        exact hmul.const_add (1 : ℝ)
      have hquot := hnum.fun_div hden hden_u_ne
      have hq_eq : q = fun e => P.U * (1 + P.tauF * e) * e / (1 + P.U * P.tauF * e) := by
        ext e; simp only [q, uEq]; ring
      rw [hq_eq]
      have hdeq : ((P.U * P.tauF * E + P.U * (1 + P.tauF * E) * 1) * (1 + P.U * P.tauF * E) -
          P.U * (1 + P.tauF * E) * E * (P.U * P.tauF)) / (1 + P.U * P.tauF * E) ^ 2 =
          1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 := by
        field_simp [hden_u_ne]
        ring
      rw [← hdeq]
      exact hquot
    have hrec_deriv : HasDerivAt (recDrive P) (dRecDrive P E) E := by
      have hnum := hq_deriv.const_mul P.J
      have hden : HasDerivAt (fun e : ℝ => 1 + P.tauD * q e)
          (P.tauD * (1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2)) E :=
        (hq_deriv.const_mul P.tauD).const_add (1 : ℝ)
      have hquot := hnum.fun_div hden hden_x_ne
      have hrec_eq : recDrive P = fun e => P.J * q e / (1 + P.tauD * q e) := by
        ext e; simp only [recDrive, xEq, q]; ring
      rw [hrec_eq]
      have hdeq : (P.J * (1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2) * (1 + P.tauD * q E) -
          P.J * q E * (P.tauD * (1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2))) /
          (1 + P.tauD * q E) ^ 2 = dRecDrive P E := by
        simp only [dRecDrive, q]
        field_simp [hden_u_ne, hden_x_ne]
        ring
      rw [← hdeq]
      exact hquot
    have hI0_deriv : HasDerivAt (I0Eq P) (dI0Eq P E) E := by
      have hlin : HasDerivAt (fun e : ℝ => e / P.alpha) (1 / P.alpha) E := by
        simpa using (hasDerivAt_id E).div_const P.alpha
      have hexp : HasDerivAt (fun e : ℝ => Real.exp (e / P.alpha) - 1)
          (Real.exp (E / P.alpha) * (1 / P.alpha)) E :=
        hlin.exp.sub_const 1
      have hexp_sub_ne : Real.exp (E / P.alpha) - 1 ≠ 0 := by
        have : 1 < Real.exp (E / P.alpha) := Real.one_lt_exp_iff.mpr (div_pos hE P.halpha)
        linarith
      have hlog := (hexp.log hexp_sub_ne).const_mul P.alpha
      have hsub : HasDerivAt (I0Eq P)
          (P.alpha * (Real.exp (E / P.alpha) * (1 / P.alpha) / (Real.exp (E / P.alpha) - 1)) -
            dRecDrive P E) E :=
        hlog.sub hrec_deriv
      convert hsub using 1
      dsimp only [dI0Eq, eqGainDeriv]
      congr 1
      have hneg : Real.exp (-E / P.alpha) = (Real.exp (E / P.alpha))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      rw [hneg]
      have he_ne : Real.exp (E / P.alpha) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h1_ne : 1 - (Real.exp (E / P.alpha))⁻¹ ≠ 0 := by
        intro h0
        have hinv : (Real.exp (E / P.alpha))⁻¹ = 1 := by linarith
        have he1 : Real.exp (E / P.alpha) = 1 := by
          have := congrArg Inv.inv hinv; simpa using this
        exact hexp_sub_ne (by linarith)
      field_simp [halpha_ne, he_ne, hexp_sub_ne, h1_ne]
    have h1U_pos : 0 < 1 - P.U := by linarith [P.hU_lt_one]
    have hprod_pos : 0 < P.U * P.tauF * E := by positivity
    have hden_u_gt1 : 1 < 1 + P.U * P.tauF * E := by linarith
    have hsq_gt1 : 1 < (1 + P.U * P.tauF * E) ^ 2 := by nlinarith
    have hfrac_lt : (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [P.hU_pos, hsq_gt1]
    have hfrac_pos : 0 < (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 := by positivity
    have hdq_pos : 0 < 1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 := by linarith
    have hdq_lt1 : 1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 < 1 := by linarith
    have hprod_x_pos : 0 < P.tauD * (uEq P E * E) := by positivity
    have hdx_gt1 : 1 < (1 + P.tauD * (uEq P E * E)) ^ 2 := by nlinarith
    have hdRec_pos : 0 < dRecDrive P E := by
      simp only [dRecDrive]; positivity
    have hdRec_lt : dRecDrive P E < P.J := by
      simp only [dRecDrive]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [P.hJ, hdq_lt1, hdx_gt1]
    exact ⟨hrec_deriv, hI0_deriv, hdRec_pos, hdRec_lt⟩
  refine ⟨heq_iff, hbounds, ?_, hderivs, ?_, ?_⟩
  · intro I0 E x u heq
    obtain ⟨hEpos, hu_val, hx_val, _⟩ := (heq_iff I0 E x u).mp heq
    have hE_rhs := heq.1
    simp only [tmRHS_E, div_eq_zero_iff, htau_ne, or_false] at hE_rhs
    have hEg : E = gain P.alpha (recDrive P E + I0) := by
      simp only [recDrive, ← hu_val, ← hx_val]
      linarith
    rw [hEg]
    have hrec_b := hbounds E hEpos
    exact ⟨hgain.2.2.2.1 (by linarith [hrec_b.2.2.2.2.1]),
           hgain.2.2.2.1 (by linarith [hrec_b.2.2.2.2.2])⟩
  · intro I0 E x u heq hI0_neg
    obtain ⟨hEpos, hu_val, hx_val, hI0_val⟩ := (heq_iff I0 E x u).mp heq
    have habs : |I0| = -I0 := abs_of_neg hI0_neg
    have habs_pos : 0 < |I0| := abs_pos.mpr (ne_of_lt hI0_neg)
    have hbal : eiBalanceRatio P I0 E x u =
        1 + P.alpha * Real.log (Real.exp (E / P.alpha) - 1) / |I0| := by
      simp only [eiBalanceRatio]
      have hnum : P.J * u * x * E = |I0| + P.alpha * Real.log (Real.exp (E / P.alpha) - 1) := by
        simp only [I0Eq, recDrive, ← hu_val, ← hx_val] at hI0_val
        linarith [habs]
      rw [hnum]
      field_simp [ne_of_gt habs_pos]
    refine ⟨hbal, ?_⟩
    rw [hbal]
    have hexp_pos : 0 < Real.exp (E / P.alpha) - 1 := by
      have : 1 < Real.exp (E / P.alpha) := Real.one_lt_exp_iff.mpr (div_pos hEpos P.halpha)
      linarith
    constructor
    · intro hgt
      have hdiv_pos : 0 < P.alpha * Real.log (Real.exp (E / P.alpha) - 1) / |I0| := by linarith
      have hmul_pos : 0 < P.alpha * Real.log (Real.exp (E / P.alpha) - 1) :=
        (div_pos_iff_of_pos_right habs_pos).mp hdiv_pos
      have hlog_pos : 0 < Real.log (Real.exp (E / P.alpha) - 1) :=
        (mul_pos_iff_of_pos_left P.halpha).mp hmul_pos
      have hgt1 : 1 < Real.exp (E / P.alpha) - 1 := (Real.log_pos_iff (le_of_lt hexp_pos)).mp hlog_pos
      have hgt2 : Real.exp (Real.log 2) < Real.exp (E / P.alpha) := by
        rw [Real.exp_log (by norm_num)]; linarith
      have hlt_div : Real.log 2 < E / P.alpha := Real.exp_lt_exp.mp hgt2
      have := (lt_div_iff₀ P.halpha).mp hlt_div
      linarith
    · intro hlt
      have hlt_div : Real.log 2 < E / P.alpha := (lt_div_iff₀ P.halpha).mpr (by linarith)
      have hgt2 : 2 < Real.exp (E / P.alpha) := by
        have := Real.exp_lt_exp.mpr hlt_div
        rwa [Real.exp_log (by norm_num)] at this
      have hlog_pos : 0 < Real.log (Real.exp (E / P.alpha) - 1) := Real.log_pos (by linarith)
      have hdiv_pos : 0 < P.alpha * Real.log (Real.exp (E / P.alpha) - 1) / |I0| :=
        div_pos (mul_pos P.halpha hlog_pos) habs_pos
      linarith
  · intro hJ_le I0 E1 x1 u1 E2 x2 u2 heq1 heq2
    obtain ⟨hE1_pos, hu1, hx1, hI1⟩ := (heq_iff I0 E1 x1 u1).mp heq1
    obtain ⟨hE2_pos, hu2, hx2, hI2⟩ := (heq_iff I0 E2 x2 u2).mp heq2
    have hdI0_pos : ∀ E, 0 < E → 0 < dI0Eq P E := by
      intro E hE
      simp only [dI0Eq, eqGainDeriv]
      have hexp_lt : Real.exp (-E / P.alpha) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hE) P.halpha)
      have hgp_pos : 0 < 1 - Real.exp (-E / P.alpha) := by linarith
      have hgp_lt1 : 1 - Real.exp (-E / P.alpha) < 1 := by linarith [Real.exp_pos (-E / P.alpha)]
      have hinv_gt1 : 1 < 1 / (1 - Real.exp (-E / P.alpha)) :=
        (one_lt_div hgp_pos).mpr hgp_lt1
      have hdRec_lt := (hderivs E hE).2.2.2
      linarith
    have hE_eq : E1 = E2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (I0Eq P) hlt
          (fun e he => (hderivs e (lt_of_lt_of_le hE1_pos he.1)).2.1.continuousAt.continuousWithinAt)
          (fun e he => (hderivs e (lt_trans hE1_pos he.1)).2.1.differentiableAt.differentiableWithinAt)
        rw [(hderivs c (lt_trans hE1_pos hc_mem.1)).2.1.deriv] at hc
        have hzero : (I0Eq P E2 - I0Eq P E1) / (E2 - E1) = 0 := by
          rw [← hI1, ← hI2, sub_self, zero_div]
        linarith [hdI0_pos c (lt_trans hE1_pos hc_mem.1)]
      · obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (I0Eq P) hgt
          (fun e he => (hderivs e (lt_of_lt_of_le hE2_pos he.1)).2.1.continuousAt.continuousWithinAt)
          (fun e he => (hderivs e (lt_trans hE2_pos he.1)).2.1.differentiableAt.differentiableWithinAt)
        rw [(hderivs c (lt_trans hE2_pos hc_mem.1)).2.1.deriv] at hc
        have hzero : (I0Eq P E1 - I0Eq P E2) / (E1 - E2) = 0 := by
          rw [← hI1, ← hI2, sub_self, zero_div]
        linarith [hdI0_pos c (lt_trans hE2_pos hc_mem.1)]
    subst hE_eq
    exact ⟨rfl, by rw [hx1, hx2], by rw [hu1, hu2]⟩

/-- Solution 4 (Exact 3x3 Jacobian Determinant-Fold Saddle-Node Identity):
    For any `P : TMParams` and any equilibrium firing rate `E > 0`, the determinant of the
    3x3 Tsodyks-Markram equilibrium Jacobian satisfies the exact algebraic identity:
      `det (tmJacEq P E) = -(eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) * dI0Eq P E`.
    Consequently, `det = 0 <-> dI0Eq = 0` (exact saddle-node criterion) and `det > 0 <-> dI0Eq < 0`
    (every middle-branch equilibrium between folds has positive determinant, hence is unstable). -/
theorem solution_jacobian_determinant_fold_identity (P : TMParams) {E : ℝ} (hE : 0 < E) :
    (tmJacEq P E).det =
      -(eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) * dI0Eq P E ∧
    ((tmJacEq P E).det = 0 ↔ dI0Eq P E = 0) ∧
    (0 < (tmJacEq P E).det ↔ dI0Eq P E < 0) ∧
    ((tmJacEq P E).det < 0 ↔ 0 < dI0Eq P E) := by
  have htau_ne : P.tau ≠ 0 := ne_of_gt P.htau
  have htauD_ne : P.tauD ≠ 0 := ne_of_gt P.htauD
  have htauF_ne : P.tauF ≠ 0 := ne_of_gt P.htauF
  have hU := P.hU_pos
  have hF := P.htauF
  have hD := P.htauD
  have hden_u_pos : 0 < 1 + P.U * P.tauF * E := by positivity
  have hden_u_ne : 1 + P.U * P.tauF * E ≠ 0 := ne_of_gt hden_u_pos
  have hu_pos : 0 < uEq P E := by
    simp only [uEq]; positivity
  have hden_x_pos : 0 < 1 + P.tauD * uEq P E * E := by positivity
  have hden_x_ne : 1 + P.tauD * uEq P E * E ≠ 0 := ne_of_gt hden_x_pos
  have hgp_pos : 0 < eqGainDeriv P E := by
    simp only [eqGainDeriv]
    have : Real.exp (-E / P.alpha) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hE) P.halpha)
    linarith
  have hgp_ne : eqGainDeriv P E ≠ 0 := ne_of_gt hgp_pos
  have hdet : (tmJacEq P E).det =
      -(eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) * dI0Eq P E := by
    simp only [Matrix.det_fin_three, tmJacEq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      dI0Eq, dRecDrive, xEq, uEq]
    have hden_x' : 1 + P.tauD * (P.U * (1 + P.tauF * E) / (1 + P.U * P.tauF * E)) * E ≠ 0 := by
      simpa only [uEq] using hden_x_ne
    have hden_x'' : 1 + P.tauD * (P.U * (1 + P.tauF * E) / (1 + P.U * P.tauF * E) * E) ≠ 0 := by
      convert hden_x' using 1; ring
    field_simp [htau_ne, htauD_ne, htauF_ne, hden_u_ne, hden_x', hden_x'', hgp_ne]
    ring
  have hpref_pos : 0 < (eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) := by
    have h1 : 0 < eqGainDeriv P E / P.tau := div_pos hgp_pos P.htau
    have h2 : 0 < 1 / P.tauD + uEq P E * E := by positivity
    have h3 : 0 < 1 / P.tauF + P.U * E := by positivity
    positivity
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [hdet]
    have hne : -((eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E)) ≠ 0 :=
      by linarith
    have heq : -(eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) * dI0Eq P E =
        -((eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E)) * dI0Eq P E := by ring
    rw [heq, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hne, fun h => Or.inr h⟩
  · rw [hdet]
    have heq : -(eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) * dI0Eq P E =
        ((eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E)) * (-dI0Eq P E) := by ring
    rw [heq, mul_pos_iff_of_pos_left hpref_pos]
    constructor <;> intro h <;> linarith
  · rw [hdet]
    have heq : -(eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) * dI0Eq P E =
        -((eqGainDeriv P E / P.tau) * (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) * dI0Eq P E) := by ring
    rw [heq, neg_lt_zero, mul_pos_iff_of_pos_left hpref_pos]

/-- Solution 5 (Exact Root-Free Cubic Classification: Routh-Hurwitz Stability, Hopf Bifurcation,
    and Shilnikov Saddle-Quantity Theorem for Classic and Opposite-Direction Saddle-Foci):
    For any real cubic `(lambda - lam1) * ((lambda - rho)^2 + om^2)` with coefficients
    `c2 = -(lam1 + 2*rho)`, `c1 = 2*lam1*rho + rho^2 + om^2`, `c0 = -lam1*(rho^2 + om^2)`
    and saddle quantity `sigma = lam1 + rho`:
    1. Exact algebraic identities:
       - `hopfQty c2 c1 c0 = -2 * rho * (sigma^2 + om^2)`,
       - `shilnikovPoly c2 c1 c0 = 2 * sigma * ((lam1 + 3*rho)^2 + om^2)`,
       - `cubicDisc c2 c1 c0 = -4 * om^2 * ((lam1 - rho)^2 + om^2)^2`.
    2. Whenever `om != 0`, `isRouthHurwitz3` characterizes stability (`lam1 < 0 ∧ rho < 0`),
       `hopfQty = 0` characterizes pure-imaginary Hopf crossing (`rho = 0`),
       `isClassicShilnikovFocus` characterizes classic Shilnikov chaos (`0 < lam1 ∧ rho < 0 ∧ |rho| < lam1`),
       local divergence expansion (`tr = lam1 + 2*rho >= 0`) automatically forces `|rho| <= sigma` and `0 < sigma`,
       `isTameOppositeFocus` characterizes non-Shilnikov opposite-direction saddle-foci
       (`lam1 < 0 ∧ 0 < rho ∧ |lam1| < |rho|`, Cortes et al. 2013 p. 6), and for any saddle-focus
       (`lam1 * rho < 0`), `|rho| < |lam1| <-> 0 < lam1 * sigma <-> 0 < c0 * (-shilnikovPoly c2 c1 c0)`.
    3. For any three real roots `(r1, r2, r3)`, `0 <= cubicDisc` (so `cubicDisc < 0` guarantees a
       non-real complex-conjugate pair) and `isRouthHurwitz3 <-> (r1 < 0 ∧ r2 < 0 ∧ r3 < 0)`. -/
theorem solution_routh_hurwitz_hopf_and_shilnikov_criterion :
    (∀ lam1 rho om : ℝ,
      let c2 := -(lam1 + 2 * rho)
      let c1 := 2 * lam1 * rho + rho ^ 2 + om ^ 2
      let c0 := -(lam1 * (rho ^ 2 + om ^ 2))
      let sigma := lam1 + rho
      hopfQty c2 c1 c0 = -2 * rho * (sigma ^ 2 + om ^ 2) ∧
      shilnikovPoly c2 c1 c0 = 2 * sigma * ((lam1 + 3 * rho) ^ 2 + om ^ 2) ∧
      cubicDisc c2 c1 c0 = -4 * om ^ 2 * ((lam1 - rho) ^ 2 + om ^ 2) ^ 2 ∧
      (om ≠ 0 →
        cubicDisc c2 c1 c0 < 0 ∧
        (rho < 0 ↔ 0 < hopfQty c2 c1 c0) ∧
        (rho = 0 ↔ hopfQty c2 c1 c0 = 0) ∧
        (0 < sigma ↔ 0 < shilnikovPoly c2 c1 c0) ∧
        (isRouthHurwitz3 c2 c1 c0 ↔ lam1 < 0 ∧ rho < 0) ∧
        (isClassicShilnikovFocus c2 c1 c0 ↔ 0 < lam1 ∧ rho < 0 ∧ |rho| < lam1) ∧
        (0 < lam1 → rho < 0 → 0 ≤ lam1 + 2 * rho → |rho| ≤ sigma ∧ 0 < sigma) ∧
        (isTameOppositeFocus c2 c1 c0 ↔ lam1 < 0 ∧ 0 < rho ∧ |lam1| < |rho|) ∧
        (lam1 * rho < 0 →
          (|rho| < |lam1| ↔ 0 < lam1 * sigma) ∧
          (|rho| < |lam1| ↔ 0 < c0 * (-shilnikovPoly c2 c1 c0))))) ∧
    (∀ r1 r2 r3 : ℝ,
      let c2 := -(r1 + r2 + r3)
      let c1 := r1 * r2 + r2 * r3 + r3 * r1
      let c0 := -(r1 * r2 * r3)
      cubicDisc c2 c1 c0 = (r1 - r2) ^ 2 * (r2 - r3) ^ 2 * (r3 - r1) ^ 2 ∧
      0 ≤ cubicDisc c2 c1 c0 ∧
      (isRouthHurwitz3 c2 c1 c0 ↔ r1 < 0 ∧ r2 < 0 ∧ r3 < 0)) := by
  constructor
  · intro lam1 rho om
    dsimp only
    have hH : hopfQty (-(lam1 + 2 * rho)) (2 * lam1 * rho + rho ^ 2 + om ^ 2)
        (-(lam1 * (rho ^ 2 + om ^ 2))) = -2 * rho * ((lam1 + rho) ^ 2 + om ^ 2) := by
      simp only [hopfQty]; ring
    have hS : shilnikovPoly (-(lam1 + 2 * rho)) (2 * lam1 * rho + rho ^ 2 + om ^ 2)
        (-(lam1 * (rho ^ 2 + om ^ 2))) = 2 * (lam1 + rho) * ((lam1 + 3 * rho) ^ 2 + om ^ 2) := by
      simp only [shilnikovPoly]; ring
    have hD : cubicDisc (-(lam1 + 2 * rho)) (2 * lam1 * rho + rho ^ 2 + om ^ 2)
        (-(lam1 * (rho ^ 2 + om ^ 2))) = -4 * om ^ 2 * ((lam1 - rho) ^ 2 + om ^ 2) ^ 2 := by
      simp only [cubicDisc]; ring
    refine ⟨hH, hS, hD, fun hom => ?_⟩
    have hom2 : 0 < om ^ 2 := sq_pos_of_ne_zero hom
    have hr2o2 : 0 < rho ^ 2 + om ^ 2 := by positivity
    have hs2o2 : 0 < (lam1 + rho) ^ 2 + om ^ 2 := by positivity
    have h3o2 : 0 < (lam1 + 3 * rho) ^ 2 + om ^ 2 := by positivity
    have hdo2 : 0 < (lam1 - rho) ^ 2 + om ^ 2 := by positivity
    have hDneg : cubicDisc (-(lam1 + 2 * rho)) (2 * lam1 * rho + rho ^ 2 + om ^ 2)
        (-(lam1 * (rho ^ 2 + om ^ 2))) < 0 := by
      rw [hD]
      have hpos : 0 < 4 * om ^ 2 * ((lam1 - rho) ^ 2 + om ^ 2) ^ 2 := by positivity
      linarith
    have hrho_neg : rho < 0 ↔ 0 < hopfQty (-(lam1 + 2 * rho)) (2 * lam1 * rho + rho ^ 2 + om ^ 2)
        (-(lam1 * (rho ^ 2 + om ^ 2))) := by
      rw [hH]
      constructor <;> intro h <;> nlinarith
    have hrho_pos : 0 < rho ↔ hopfQty (-(lam1 + 2 * rho)) (2 * lam1 * rho + rho ^ 2 + om ^ 2)
        (-(lam1 * (rho ^ 2 + om ^ 2))) < 0 := by
      rw [hH]
      constructor <;> intro h <;> nlinarith
    have hrho_zero : rho = 0 ↔ hopfQty (-(lam1 + 2 * rho)) (2 * lam1 * rho + rho ^ 2 + om ^ 2)
        (-(lam1 * (rho ^ 2 + om ^ 2))) = 0 := by
      rw [hH]
      constructor
      · intro hr; rw [hr]; ring
      · intro hz
        have hne : (lam1 + rho) ^ 2 + om ^ 2 ≠ 0 := ne_of_gt hs2o2
        have : -2 * rho = 0 := (mul_eq_zero.mp hz).resolve_right hne
        linarith
    have hsig_pos : 0 < lam1 + rho ↔ 0 < shilnikovPoly (-(lam1 + 2 * rho))
        (2 * lam1 * rho + rho ^ 2 + om ^ 2) (-(lam1 * (rho ^ 2 + om ^ 2))) := by
      rw [hS]
      constructor <;> intro h <;> nlinarith
    have hlam_pos : 0 < lam1 ↔ -(lam1 * (rho ^ 2 + om ^ 2)) < 0 := by
      constructor <;> intro h <;> nlinarith
    have hlam_neg : lam1 < 0 ↔ 0 < -(lam1 * (rho ^ 2 + om ^ 2)) := by
      constructor <;> intro h <;> nlinarith
    refine ⟨hDneg, hrho_neg, hrho_zero, hsig_pos, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [isRouthHurwitz3]
      constructor
      · rintro ⟨_, hc0, hHpos⟩
        exact ⟨hlam_neg.mpr hc0, hrho_neg.mpr hHpos⟩
      · rintro ⟨hl, hr⟩
        exact ⟨by linarith, hlam_neg.mp hl, hrho_neg.mp hr⟩
    · simp only [isClassicShilnikovFocus]
      constructor
      · rintro ⟨_, hc0, hHpos, hSpos⟩
        have hl : 0 < lam1 := hlam_pos.mpr hc0
        have hr : rho < 0 := hrho_neg.mpr hHpos
        have hs : 0 < lam1 + rho := hsig_pos.mpr hSpos
        rw [abs_of_neg hr]
        exact ⟨hl, hr, by linarith⟩
      · rintro ⟨hl, hr, habs⟩
        rw [abs_of_neg hr] at habs
        exact ⟨hDneg, hlam_pos.mp hl, hrho_neg.mp hr, hsig_pos.mp (by linarith)⟩
    · intro hl hr htr
      rw [abs_of_neg hr]
      exact ⟨by linarith, by linarith⟩
    · simp only [isTameOppositeFocus]
      constructor
      · rintro ⟨_, hc0, hHneg, hSpos⟩
        have hl : lam1 < 0 := hlam_neg.mpr hc0
        have hr : 0 < rho := hrho_pos.mpr hHneg
        have hs : 0 < lam1 + rho := hsig_pos.mpr hSpos
        rw [abs_of_neg hl, abs_of_pos hr]
        exact ⟨hl, hr, by linarith⟩
      · rintro ⟨hl, hr, habs⟩
        rw [abs_of_neg hl, abs_of_pos hr] at habs
        exact ⟨hDneg, hlam_neg.mp hl, hrho_pos.mp hr, hsig_pos.mp (by linarith)⟩
    · intro hlr
      have h1 : |rho| < |lam1| ↔ 0 < lam1 * (lam1 + rho) := by
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hlr)) with hl_neg | hl_pos
        · have hr_pos : 0 < rho := by nlinarith
          rw [abs_of_pos hr_pos, abs_of_neg hl_neg]
          constructor <;> intro h <;> nlinarith
        · have hr_neg : rho < 0 := by nlinarith
          rw [abs_of_neg hr_neg, abs_of_pos hl_pos]
          constructor <;> intro h <;> nlinarith
      refine ⟨h1, ?_⟩
      rw [h1, hS]
      have hprod_eq : -(lam1 * (rho ^ 2 + om ^ 2)) * -(2 * (lam1 + rho) * ((lam1 + 3 * rho) ^ 2 + om ^ 2)) =
          (lam1 * (lam1 + rho)) * (2 * (rho ^ 2 + om ^ 2) * ((lam1 + 3 * rho) ^ 2 + om ^ 2)) := by ring
      rw [hprod_eq]
      have hfac_pos : 0 < 2 * (rho ^ 2 + om ^ 2) * ((lam1 + 3 * rho) ^ 2 + om ^ 2) := by positivity
      exact (mul_pos_iff_of_pos_right hfac_pos).symm
  · intro r1 r2 r3
    dsimp only
    have hD : cubicDisc (-(r1 + r2 + r3)) (r1 * r2 + r2 * r3 + r3 * r1) (-(r1 * r2 * r3)) =
        (r1 - r2) ^ 2 * (r2 - r3) ^ 2 * (r3 - r1) ^ 2 := by
      simp only [cubicDisc]; ring
    have hH : hopfQty (-(r1 + r2 + r3)) (r1 * r2 + r2 * r3 + r3 * r1) (-(r1 * r2 * r3)) =
        -(r1 + r2) * (r2 + r3) * (r3 + r1) := by
      simp only [hopfQty]; ring
    refine ⟨hD, ?_, ?_⟩
    · rw [hD]; positivity
    · simp only [isRouthHurwitz3, hH]
      constructor
      · rintro ⟨hc2, hc0, hHpos⟩
        have hprod_neg : r1 * r2 * r3 < 0 := by linarith
        have hsum_neg : r1 + r2 + r3 < 0 := by linarith
        have hno_pos : ∀ a b c : ℝ, a + b + c < 0 → a * b * c < 0 →
            0 < -(a + b) * (b + c) * (c + a) → a < 0 := by
          intro a b c hs hp hh
          by_contra ha
          push Not at ha
          have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 => by rw [← h0] at hp; simp at hp
          have hbc_neg : b * c < 0 := by nlinarith
          have hbc_sum_neg : b + c < 0 := by linarith
          have hident : -(a + b) * (b + c) * (c + a) = -(b + c) * (a * (a + b + c) + b * c) := by ring
          rw [hident] at hh
          have hbr_neg : a * (a + b + c) + b * c < 0 := by nlinarith
          have hneg_bc : 0 < -(b + c) := by linarith
          nlinarith
        refine ⟨hno_pos r1 r2 r3 hsum_neg hprod_neg hHpos,
                hno_pos r2 r3 r1 (by linarith) (by linarith) (by linarith [show -(r2 + r3) * (r3 + r1) * (r1 + r2) = -(r1 + r2) * (r2 + r3) * (r3 + r1) by ring]),
                hno_pos r3 r1 r2 (by linarith) (by linarith) (by linarith [show -(r3 + r1) * (r1 + r2) * (r2 + r3) = -(r1 + r2) * (r2 + r3) * (r3 + r1) by ring])⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by linarith, ?_, ?_⟩
        · have : r1 * r2 * r3 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3
          linarith
        · have h12 : 0 < -(r1 + r2) := by linarith
          have h23 : r2 + r3 < 0 := by linarith
          have h31 : r3 + r1 < 0 := by linarith
          have hprod : 0 < (r2 + r3) * (r3 + r1) := mul_pos_of_neg_of_neg h23 h31
          nlinarith

/-! ### Private exponential / continuity helpers for Cortes et al. (2013) Table S1 certification -/

private lemma exp_rat_bounds_pos {p q : ℕ} {lo hi : ℝ} (hq : 0 < q) (hhi : 0 < hi)
    (h1 : lo ^ q < (Real.exp 1) ^ p) (h2 : (Real.exp 1) ^ p < hi ^ q) :
    lo < Real.exp ((p : ℝ) / (q : ℝ)) ∧ Real.exp ((p : ℝ) / (q : ℝ)) < hi := by
  have hpow : (Real.exp ((p : ℝ) / (q : ℝ))) ^ q = (Real.exp 1) ^ p := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one]
    congr 1
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
    field_simp [hqne]
  constructor
  · by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle q
    linarith [hpow, h1]
  · by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (le_of_lt hhi) hle q
    linarith [hpow, h2]

private lemma exp_neg_from_pos {x lo hi : ℝ} (hlo : 0 < lo)
    (h1 : lo < Real.exp x) (h2 : Real.exp x < hi) :
    1 / hi < Real.exp (-x) ∧ Real.exp (-x) < 1 / lo := by
  have hhi : 0 < hi := lt_trans (lt_trans hlo h1) h2
  rw [Real.exp_neg, ← one_div]
  exact ⟨one_div_lt_one_div_of_lt (Real.exp_pos x) h2,
         one_div_lt_one_div_of_lt hlo h1⟩

private lemma exp_one_bounds :
    (271828 / 100000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (271829 / 100000 : ℝ) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

private lemma eqGainDeriv_bounds_3 :
    (8646 / 10000 : ℝ) < eqGainDeriv cortes2013Params 3 ∧
    eqGainDeriv cortes2013Params 3 < (8647 / 10000 : ℝ) := by
  obtain ⟨he1, he2⟩ := exp_one_bounds
  have h2_lo : (7389 / 1000 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have h2_hi : (Real.exp 1) ^ 2 < (7390 / 1000 : ℝ) := by nlinarith
  have hexp2 : (7389 / 1000 : ℝ) < Real.exp 2 ∧ Real.exp 2 < (7390 / 1000 : ℝ) := by
    have h := exp_rat_bounds_pos (p := 2) (q := 1) (lo := 7389 / 1000) (hi := 7390 / 1000)
      (by norm_num) (by norm_num) (by simpa using h2_lo) (by simpa using h2_hi)
    simpa using h
  have hneg := exp_neg_from_pos (by norm_num) hexp2.1 hexp2.2
  simp only [eqGainDeriv, cortes2013Params]
  have harg : (-3 / (3 / 2 : ℝ)) = -2 := by norm_num
  rw [harg]
  constructor <;> linarith

private lemma eqGainDeriv_bounds_9_2 :
    (9502 / 10000 : ℝ) < eqGainDeriv cortes2013Params (9 / 2) ∧
    eqGainDeriv cortes2013Params (9 / 2) < (9503 / 10000 : ℝ) := by
  obtain ⟨he1, he2⟩ := exp_one_bounds
  have hsq1 : (7389 / 1000 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have hsq2 : (Real.exp 1) ^ 2 < (7390 / 1000 : ℝ) := by nlinarith
  have h3_lo : (20085 / 1000 : ℝ) < (Real.exp 1) ^ 3 := by
    have : (Real.exp 1) ^ 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by ring
    nlinarith
  have h3_hi : (Real.exp 1) ^ 3 < (20089 / 1000 : ℝ) := by
    have : (Real.exp 1) ^ 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by ring
    nlinarith
  have hexp3 : (20085 / 1000 : ℝ) < Real.exp 3 ∧ Real.exp 3 < (20089 / 1000 : ℝ) := by
    have h := exp_rat_bounds_pos (p := 3) (q := 1) (lo := 20085 / 1000) (hi := 20089 / 1000)
      (by norm_num) (by norm_num) (by simpa using h3_lo) (by simpa using h3_hi)
    simpa using h
  have hneg := exp_neg_from_pos (by norm_num) hexp3.1 hexp3.2
  simp only [eqGainDeriv, cortes2013Params]
  have harg : (-(9 / 2 : ℝ) / (3 / 2 : ℝ)) = -3 := by norm_num
  rw [harg]
  constructor <;> linarith

private lemma eqGainDeriv_bounds_15_2 :
    (9932 / 10000 : ℝ) < eqGainDeriv cortes2013Params (15 / 2) ∧
    eqGainDeriv cortes2013Params (15 / 2) < (9933 / 10000 : ℝ) := by
  obtain ⟨he1, he2⟩ := exp_one_bounds
  have h2_lo : (738904 / 100000 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have h2_hi : (Real.exp 1) ^ 2 < (738911 / 100000 : ℝ) := by nlinarith
  have h4_lo : (54597 / 1000 : ℝ) < (Real.exp 1) ^ 4 := by
    have : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
    nlinarith
  have h4_hi : (Real.exp 1) ^ 4 < (54600 / 1000 : ℝ) := by
    have : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
    nlinarith
  have h5_lo : (14841 / 100 : ℝ) < (Real.exp 1) ^ 5 := by
    have : (Real.exp 1) ^ 5 = (Real.exp 1) ^ 4 * Real.exp 1 := by ring
    nlinarith
  have h5_hi : (Real.exp 1) ^ 5 < (14842 / 100 : ℝ) := by
    have : (Real.exp 1) ^ 5 = (Real.exp 1) ^ 4 * Real.exp 1 := by ring
    nlinarith
  have hexp5 : (14841 / 100 : ℝ) < Real.exp 5 ∧ Real.exp 5 < (14842 / 100 : ℝ) := by
    have h := exp_rat_bounds_pos (p := 5) (q := 1) (lo := 14841 / 100) (hi := 14842 / 100)
      (by norm_num) (by norm_num) (by simpa using h5_lo) (by simpa using h5_hi)
    simpa using h
  have hneg := exp_neg_from_pos (by norm_num) hexp5.1 hexp5.2
  simp only [eqGainDeriv, cortes2013Params]
  have harg : (-(15 / 2 : ℝ) / (3 / 2 : ℝ)) = -5 := by norm_num
  rw [harg]
  constructor <;> linarith

private lemma eqGainDeriv_bounds_18_5 :
    (9092 / 10000 : ℝ) < eqGainDeriv cortes2013Params (18 / 5) ∧
    eqGainDeriv cortes2013Params (18 / 5) < (9093 / 10000 : ℝ) := by
  obtain ⟨he1, he2⟩ := exp_one_bounds
  have h12_lo : (162753 : ℝ) < (Real.exp 1) ^ 12 := by
    have hlt := pow_lt_pow_left₀ he1 (by norm_num) (show 12 ≠ 0 by norm_num)
    have hnum : (162753 : ℝ) < (271828 / 100000 : ℝ) ^ 12 := by norm_num
    linarith
  have h12_hi : (Real.exp 1) ^ 12 < (162762 : ℝ) := by
    have hlt := pow_lt_pow_left₀ he2 (le_of_lt (Real.exp_pos 1)) (show 12 ≠ 0 by norm_num)
    have hnum : (271829 / 100000 : ℝ) ^ 12 < (162762 : ℝ) := by norm_num
    linarith
  have hexp : (11023 / 1000 : ℝ) < Real.exp ((12 : ℕ) / (5 : ℕ)) ∧
      Real.exp ((12 : ℕ) / (5 : ℕ)) < (11024 / 1000 : ℝ) :=
    exp_rat_bounds_pos (p := 12) (q := 5) (by norm_num) (by norm_num)
      (by norm_num at h12_lo ⊢; linarith) (by norm_num at h12_hi ⊢; linarith)
  have hneg := exp_neg_from_pos (by norm_num) hexp.1 hexp.2
  simp only [eqGainDeriv, cortes2013Params]
  have harg : (-(18 / 5 : ℝ) / (3 / 2 : ℝ)) = -((12 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
  rw [harg]
  constructor <;> linarith

private lemma eqGainDeriv_bounds_15_4 :
    (9179 / 10000 : ℝ) < eqGainDeriv cortes2013Params (15 / 4) ∧
    eqGainDeriv cortes2013Params (15 / 4) < (9180 / 10000 : ℝ) := by
  obtain ⟨he1, he2⟩ := exp_one_bounds
  have h5_lo : (14841 / 100 : ℝ) < (Real.exp 1) ^ 5 := by
    have hlt := pow_lt_pow_left₀ he1 (by norm_num) (show 5 ≠ 0 by norm_num)
    have hnum : (14841 / 100 : ℝ) < (271828 / 100000 : ℝ) ^ 5 := by norm_num
    linarith
  have h5_hi : (Real.exp 1) ^ 5 < (14842 / 100 : ℝ) := by
    have hlt := pow_lt_pow_left₀ he2 (le_of_lt (Real.exp_pos 1)) (show 5 ≠ 0 by norm_num)
    have hnum : (271829 / 100000 : ℝ) ^ 5 < (14842 / 100 : ℝ) := by norm_num
    linarith
  have hexp : (12182 / 1000 : ℝ) < Real.exp ((5 : ℕ) / (2 : ℕ)) ∧
      Real.exp ((5 : ℕ) / (2 : ℕ)) < (12183 / 1000 : ℝ) :=
    exp_rat_bounds_pos (p := 5) (q := 2) (by norm_num) (by norm_num)
      (by norm_num at h5_lo ⊢; linarith) (by norm_num at h5_hi ⊢; linarith)
  have hneg := exp_neg_from_pos (by norm_num) hexp.1 hexp.2
  simp only [eqGainDeriv, cortes2013Params]
  have harg : (-(15 / 4 : ℝ) / (3 / 2 : ℝ)) = -((5 : ℕ) / (2 : ℕ) : ℝ) := by norm_num
  rw [harg]
  constructor <;> linarith

private lemma eqGainDeriv_bounds_36_5 :
    (9917 / 10000 : ℝ) < eqGainDeriv cortes2013Params (36 / 5) ∧
    eqGainDeriv cortes2013Params (36 / 5) < (9918 / 10000 : ℝ) := by
  obtain ⟨he1, he2⟩ := exp_one_bounds
  have h24_lo : (26488600000 : ℝ) < (Real.exp 1) ^ 24 := by
    have hlt := pow_lt_pow_left₀ he1 (by norm_num) (show 24 ≠ 0 by norm_num)
    have hnum : (26488600000 : ℝ) < (271828 / 100000 : ℝ) ^ 24 := by norm_num
    linarith
  have h24_hi : (Real.exp 1) ^ 24 < (26491500000 : ℝ) := by
    have hlt := pow_lt_pow_left₀ he2 (le_of_lt (Real.exp_pos 1)) (show 24 ≠ 0 by norm_num)
    have hnum : (271829 / 100000 : ℝ) ^ 24 < (26491500000 : ℝ) := by norm_num
    linarith
  have hexp : (12150 / 100 : ℝ) < Real.exp ((24 : ℕ) / (5 : ℕ)) ∧
      Real.exp ((24 : ℕ) / (5 : ℕ)) < (12152 / 100 : ℝ) :=
    exp_rat_bounds_pos (p := 24) (q := 5) (by norm_num) (by norm_num)
      (by norm_num at h24_lo ⊢; linarith) (by norm_num at h24_hi ⊢; linarith)
  have hneg := exp_neg_from_pos (by norm_num) hexp.1 hexp.2
  simp only [eqGainDeriv, cortes2013Params]
  have harg : (-(36 / 5 : ℝ) / (3 / 2 : ℝ)) = -((24 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
  rw [harg]
  constructor <;> linarith

/-- Helper: continuity of `dI0Eq P` on `(0, inf)`. -/
private lemma continuousOn_dI0Eq (P : TMParams) :
    ContinuousOn (dI0Eq P) (Set.Ioi 0) := by
  have hU := P.hU_pos
  have hF := P.htauF
  have hD := P.htauD
  have hcont_gp : Continuous (eqGainDeriv P) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_neg.div_const P.alpha))
  have hcont_u : ContinuousOn (uEq P) (Set.Ioi 0) := by
    refine ContinuousOn.div
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
    intro E hE
    have hEpos : 0 < E := hE
    have : 0 < 1 + P.U * P.tauF * E := by positivity
    exact ne_of_gt this
  have hcont_inv_gp : ContinuousOn (fun E => 1 / eqGainDeriv P E) (Set.Ioi 0) := by
    refine ContinuousOn.div continuousOn_const hcont_gp.continuousOn ?_
    intro E hE
    have hEpos : 0 < E := hE
    simp only [eqGainDeriv]
    have : Real.exp (-E / P.alpha) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hEpos) P.halpha)
    linarith
  have hcont_dRec : ContinuousOn (dRecDrive P) (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun E => 1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2) (Set.Ioi 0) := by
      refine continuousOn_const.sub (ContinuousOn.div continuousOn_const
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) ?_)
      intro E hE
      have hEpos : 0 < E := hE
      have : 0 < (1 + P.U * P.tauF * E) ^ 2 := by positivity
      exact ne_of_gt this
    refine ContinuousOn.div (continuousOn_const.mul h1)
      ((continuousOn_const.add (continuousOn_const.mul (hcont_u.mul continuousOn_id))).pow 2) ?_
    intro E hE
    have hEpos : 0 < E := hE
    have hu_pos : 0 < uEq P E := by simp only [uEq]; positivity
    have : 0 < (1 + P.tauD * (uEq P E * E)) ^ 2 := by positivity
    exact ne_of_gt this
  exact hcont_inv_gp.sub hcont_dRec

/-- Helper: monotone bound `t^2 / (2 * (1 - t)) <= hi^2 / (2 * (1 - hi))` for `0 <= t <= hi < 1`. -/
private lemma div_sq_le_of_le {t hi : ℝ} (ht0 : 0 ≤ t) (hle : t ≤ hi) (hhi1 : hi < 1) :
    t ^ 2 / (2 * (1 - t)) ≤ hi ^ 2 / (2 * (1 - hi)) := by
  have hd1 : 0 < 2 * (1 - t) := by linarith
  have hd2 : 0 < 2 * (1 - hi) := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq : t ^ 2 ≤ hi ^ 2 := by nlinarith
  have h1m : 1 - hi ≤ 1 - t := by linarith
  nlinarith

/-- Closed-form expansion of `charC2 (tmJacEq P E)` without unfolding `uEq` or `xEq`. -/
private lemma charC2_tmJacEq (P : TMParams) (E : ℝ) :
    charC2 (tmJacEq P E) =
      (1 - eqGainDeriv P E * P.J * uEq P E * xEq P E) / P.tau +
      (1 / P.tauD + uEq P E * E) +
      (1 / P.tauF + P.U * E) := by
  simp only [charC2, tmJacEq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Closed-form expansion of `charC1 (tmJacEq P E)` without unfolding `uEq` or `xEq`. -/
private lemma charC1_tmJacEq (P : TMParams) (E : ℝ) :
    charC1 (tmJacEq P E) =
      ((1 - eqGainDeriv P E * P.J * uEq P E * xEq P E) / P.tau) * (1 / P.tauD + uEq P E * E) +
      ((1 - eqGainDeriv P E * P.J * uEq P E * xEq P E) / P.tau) * (1 / P.tauF + P.U * E) +
      (eqGainDeriv P E * P.J * uEq P E * E / P.tau) * (uEq P E * xEq P E) -
      (eqGainDeriv P E * P.J * xEq P E * E / P.tau) * (P.U * (1 - uEq P E)) +
      (1 / P.tauD + uEq P E * E) * (1 / P.tauF + P.U * E) := by
  simp only [charC1, tmJacEq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Closed-form expansion of `charC0 (tmJacEq P E)` without unfolding `uEq` or `xEq`. -/
private lemma charC0_tmJacEq (P : TMParams) (E : ℝ) :
    charC0 (tmJacEq P E) =
      ((1 - eqGainDeriv P E * P.J * uEq P E * xEq P E) / P.tau) * (1 / P.tauD + uEq P E * E) *
        (1 / P.tauF + P.U * E) +
      (eqGainDeriv P E * P.J * uEq P E * E / P.tau) * (uEq P E * xEq P E) * (1 / P.tauF + P.U * E) +
      (eqGainDeriv P E * P.J * uEq P E * E / P.tau) * (xEq P E * E) * (P.U * (1 - uEq P E)) -
      (eqGainDeriv P E * P.J * xEq P E * E / P.tau) * (1 / P.tauD + uEq P E * E) *
        (P.U * (1 - uEq P E)) := by
  simp only [charC0, Matrix.det_fin_three, tmJacEq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Helper: continuity of `fun E => hopfQty (charC2 (tmJacEq P E)) (charC1 (tmJacEq P E)) (charC0 (tmJacEq P E))`
    on `(0, inf)`. -/
private lemma continuousOn_hopfQty_tmJacEq (P : TMParams) :
    ContinuousOn (fun E =>
      hopfQty (charC2 (tmJacEq P E)) (charC1 (tmJacEq P E)) (charC0 (tmJacEq P E)))
      (Set.Ioi 0) := by
  have hU := P.hU_pos
  have hF := P.htauF
  have hD := P.htauD
  have hgp : ContinuousOn (eqGainDeriv P) (Set.Ioi 0) :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_neg.div_const P.alpha))).continuousOn
  have hu : ContinuousOn (uEq P) (Set.Ioi 0) := by
    refine ContinuousOn.div
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
    intro E hE; have hEpos : 0 < E := hE; exact ne_of_gt (by positivity)
  have hx : ContinuousOn (xEq P) (Set.Ioi 0) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add ((continuousOn_const.mul hu).mul continuousOn_id)) ?_
    intro E hE
    have hEpos : 0 < E := hE
    have hu_pos : 0 < uEq P E := by simp only [uEq]; positivity
    exact ne_of_gt (by positivity)
  have ha11 : ContinuousOn (fun E => (1 - eqGainDeriv P E * P.J * uEq P E * xEq P E) / P.tau) (Set.Ioi 0) :=
    (continuousOn_const.sub (((hgp.mul continuousOn_const).mul hu).mul hx)).div_const P.tau
  have ha12 : ContinuousOn (fun E => eqGainDeriv P E * P.J * uEq P E * E / P.tau) (Set.Ioi 0) :=
    (((hgp.mul continuousOn_const).mul hu).mul continuousOn_id).div_const P.tau
  have ha13 : ContinuousOn (fun E => eqGainDeriv P E * P.J * xEq P E * E / P.tau) (Set.Ioi 0) :=
    (((hgp.mul continuousOn_const).mul hx).mul continuousOn_id).div_const P.tau
  have ha21 : ContinuousOn (fun E => uEq P E * xEq P E) (Set.Ioi 0) := hu.mul hx
  have ha22 : ContinuousOn (fun E => 1 / P.tauD + uEq P E * E) (Set.Ioi 0) :=
    continuousOn_const.add (hu.mul continuousOn_id)
  have ha23 : ContinuousOn (fun E => xEq P E * E) (Set.Ioi 0) := hx.mul continuousOn_id
  have ha31 : ContinuousOn (fun E => P.U * (1 - uEq P E)) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_const.sub hu)
  have ha33 : ContinuousOn (fun E => 1 / P.tauF + P.U * E) (Set.Ioi 0) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hc2 : ContinuousOn (fun E => charC2 (tmJacEq P E)) (Set.Ioi 0) := by
    have h := (ha11.add ha22).add ha33
    exact h.congr fun E _ => charC2_tmJacEq P E
  have hc1 : ContinuousOn (fun E => charC1 (tmJacEq P E)) (Set.Ioi 0) := by
    have h := ((((ha11.mul ha22).add (ha11.mul ha33)).add (ha12.mul ha21)).sub (ha13.mul ha31)).add
      (ha22.mul ha33)
    exact h.congr fun E _ => charC1_tmJacEq P E
  have hc0 : ContinuousOn (fun E => charC0 (tmJacEq P E)) (Set.Ioi 0) := by
    have h := ((((ha11.mul ha22).mul ha33).add ((ha12.mul ha21).mul ha33)).add
      ((ha12.mul ha23).mul ha31)).sub ((ha13.mul ha22).mul ha31)
    exact h.congr fun E _ => charC0_tmJacEq P E
  exact (hc2.mul hc1).sub hc0

/-- Opaque box lemma for E = 3 classic Shilnikov saddle-focus (prevents matrix unfolding in nlinarith). -/
private lemma box_classic_shilnikov_3 {c2 c1 c0 : ℝ}
    (h2l : -1529 / 100 < c2) (h2u : c2 < -1527 / 100)
    (h1l : -2267 / 100 < c1) (h1u : c1 < -2257 / 100)
    (h0l : -1264 / 10 < c0) (h0u : c0 < -1262 / 10) :
    isClassicShilnikovFocus c2 c1 c0 ∧ 15 < -c2 := by
  have hH_pos : 0 < hopfQty c2 c1 c0 := by
    simp only [hopfQty]; nlinarith
  have hS_pos : 0 < shilnikovPoly c2 c1 c0 := by
    simp only [shilnikovPoly]
    have hc2_sq : (1527 / 100 : ℝ) ^ 2 < c2 ^ 2 := by nlinarith
    have hc2_cu : c2 ^ 3 < -(1527 / 100 : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hD_neg : cubicDisc c2 c1 c0 < 0 := by
    simp only [cubicDisc]
    have hc2_sq_lo : (1527 / 100 : ℝ) ^ 2 < c2 ^ 2 := by nlinarith
    have hc2_sq_hi : c2 ^ 2 < (1529 / 100 : ℝ) ^ 2 := by nlinarith
    have hc1_sq_hi : c1 ^ 2 < (2267 / 100 : ℝ) ^ 2 := by nlinarith
    have hc0_sq_lo : (1262 / 10 : ℝ) ^ 2 < c0 ^ 2 := by nlinarith
    have hc2_cu_hi : c2 ^ 3 < -(1527 / 100 : ℝ) ^ 3 := by nlinarith
    have hc1_cu_lo : -(2267 / 100 : ℝ) ^ 3 < c1 ^ 3 := by nlinarith
    have ht1 : 18 * c2 * c1 * c0 < 18 * (-1527 / 100) * (-2257 / 100) * (-1262 / 10) := by
      have h12 : (1527 / 100 : ℝ) * (2257 / 100) < c2 * c1 := by nlinarith
      nlinarith
    have ht2 : -4 * c2 ^ 3 * c0 < -4 * (-(1527 / 100 : ℝ) ^ 3) * (-1262 / 10) := by nlinarith
    have ht3 : c2 ^ 2 * c1 ^ 2 < (1529 / 100 : ℝ) ^ 2 * (2267 / 100) ^ 2 := by nlinarith
    nlinarith
  exact ⟨⟨hD_neg, by linarith, hH_pos, hS_pos⟩, by linarith⟩

/-- Opaque box lemma for E = 9/2 tame opposite-direction saddle-focus. -/
private lemma box_tame_opposite_45 {c2 c1 c0 : ℝ}
    (h2l : -1456 / 100 < c2) (h2u : c2 < -1454 / 100)
    (h1l : 66 < c1) (h1u : c1 < 6609 / 100)
    (h0l : 7689 / 100 < c0) (h0u : c0 < 7703 / 100) :
    isTameOppositeFocus c2 c1 c0 := by
  have hH_neg : hopfQty c2 c1 c0 < 0 := by simp only [hopfQty]; nlinarith
  have hS_pos : 0 < shilnikovPoly c2 c1 c0 := by
    simp only [shilnikovPoly]
    have hc2_sq : (1454 / 100 : ℝ) ^ 2 < c2 ^ 2 := by nlinarith
    have hc2_cu : c2 ^ 3 < -(1454 / 100 : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hD_neg : cubicDisc c2 c1 c0 < 0 := by
    simp only [cubicDisc]
    have hc2_sq_hi : c2 ^ 2 < (1456 / 100 : ℝ) ^ 2 := by nlinarith
    have hc1_sq_lo : (66 : ℝ) ^ 2 < c1 ^ 2 := by nlinarith
    have hc1_sq_hi : c1 ^ 2 < (6609 / 100 : ℝ) ^ 2 := by nlinarith
    have hc0_sq_lo : (7689 / 100 : ℝ) ^ 2 < c0 ^ 2 := by nlinarith
    have hc2_cu_lo : -(1456 / 100 : ℝ) ^ 3 < c2 ^ 3 := by nlinarith
    have hc1_cu_lo : (66 : ℝ) ^ 3 < c1 ^ 3 := by nlinarith
    have ht1 : 18 * c2 * c1 * c0 < 18 * (-1454 / 100) * 66 * (7689 / 100) := by
      have h12 : c2 * c1 < (-1454 / 100 : ℝ) * 66 := by nlinarith
      nlinarith
    have ht2 : -4 * c2 ^ 3 * c0 < -4 * (-(1456 / 100 : ℝ) ^ 3) * (7703 / 100) := by nlinarith
    have ht3 : c2 ^ 2 * c1 ^ 2 < (1456 / 100 : ℝ) ^ 2 * (6609 / 100) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hD_neg, by linarith, hH_neg, hS_pos⟩

/-- Opaque box lemma for E = 15/2 stable damped-oscillatory up-state focus-node. -/
private lemma box_stable_focus_75 {c2 c1 c0 : ℝ}
    (h2l : 395 / 100 < c2) (h2u : c2 < 397 / 100)
    (h1l : 3989 / 10 < c1) (h1u : c1 < 3991 / 10)
    (h0l : 10769 / 10 < c0) (h0u : c0 < 10772 / 10) :
    isRouthHurwitz3 c2 c1 c0 ∧ cubicDisc c2 c1 c0 < 0 := by
  have hH_pos : 0 < hopfQty c2 c1 c0 := by simp only [hopfQty]; nlinarith
  have hD_neg : cubicDisc c2 c1 c0 < 0 := by
    simp only [cubicDisc]
    have hc2_sq_lo : (395 / 100 : ℝ) ^ 2 < c2 ^ 2 := by nlinarith
    have hc2_sq_hi : c2 ^ 2 < (397 / 100 : ℝ) ^ 2 := by nlinarith
    have hc1_sq_lo : (3989 / 10 : ℝ) ^ 2 < c1 ^ 2 := by nlinarith
    have hc1_sq_hi : c1 ^ 2 < (3991 / 10 : ℝ) ^ 2 := by nlinarith
    have hc0_sq_lo : (10769 / 10 : ℝ) ^ 2 < c0 ^ 2 := by nlinarith
    have hc2_cu_lo : (395 / 100 : ℝ) ^ 3 < c2 ^ 3 := by nlinarith
    have hc1_cu_lo : (3989 / 10 : ℝ) ^ 3 < c1 ^ 3 := by nlinarith
    have ht1 : 18 * c2 * c1 * c0 < 18 * (397 / 100) * (3991 / 10) * (10772 / 10) := by
      have h12 : c2 * c1 < (397 / 100 : ℝ) * (3991 / 10) := by nlinarith
      nlinarith
    have ht2 : -4 * c2 ^ 3 * c0 < -4 * (395 / 100 : ℝ) ^ 3 * (10769 / 10) := by nlinarith
    have ht3 : c2 ^ 2 * c1 ^ 2 < (397 / 100 : ℝ) ^ 2 * (3991 / 10) ^ 2 := by nlinarith
    nlinarith
  exact ⟨⟨by linarith, by linarith, hH_pos⟩, hD_neg⟩

/-- Opaque sign-pattern Routh-Hurwitz positivity helper (prevents matrix unfolding in Theorem 8). -/
private lemma hopfQty_pos_of_sign_pattern {a11 a12 a13 a21 a22 a23 a31 a33 : ℝ}
    (h11 : 0 < a11) (h12 : 0 < a12) (h22 : 0 < a22) (h33 : 0 < a33)
    (hp1 : a13 * a31 < a12 * a21) (hp2 : a23 * a31 < a21 * a22) (hp3 : a13 * a31 < a22 * a33) :
    0 < hopfQty (a11 + a22 + a33)
      (a11 * a22 + a11 * a33 + a12 * a21 - a13 * a31 + a22 * a33)
      (a11 * a22 * a33 + a12 * a21 * a33 + a12 * a23 * a31 - a13 * a22 * a31) := by
  simp only [hopfQty]
  have hdecomp : (a11 + a22 + a33) * (a11 * a22 + a11 * a33 + a12 * a21 - a13 * a31 + a22 * a33) -
      (a11 * a22 * a33 + a12 * a21 * a33 + a12 * a23 * a31 - a13 * a22 * a31) =
      a11 ^ 2 * (a22 + a33) + a11 * a22 ^ 2 + 2 * a11 * a22 * a33 + a11 * a33 ^ 2 + a22 ^ 2 * a33 +
      a11 * (a12 * a21 - a13 * a31) + a12 * (a21 * a22 - a23 * a31) + a33 * (a22 * a33 - a13 * a31) := by
    ring
  rw [hdecomp]
  have ht1 : 0 < a11 ^ 2 * (a22 + a33) + a11 * a22 ^ 2 + 2 * a11 * a22 * a33 + a11 * a33 ^ 2 + a22 ^ 2 * a33 := by
    positivity
  have ht2 : 0 < a11 * (a12 * a21 - a13 * a31) := mul_pos h11 (by linarith)
  have ht3 : 0 < a12 * (a21 * a22 - a23 * a31) := mul_pos h12 (by linarith)
  have ht4 : 0 < a33 * (a22 * a33 - a13 * a31) := mul_pos h33 (by linarith)
  linarith

/-- Solution 6 (Machine-Verified Certification of Cortes et al. 2013 Table S1 Saddle-Foci and Up-State):
    At the exact Cortes et al. (2013) Table S1 parameters (`J = 3.07`, `tau = 0.013`, `tauD = 0.2`,
    `tauF = 1.5`, `U = 0.3`, `alpha = 1.5`):
    1. Middle-branch equilibrium `E = 3` (with `I0 in (-1.77, -1.76)`, adjacent to `HO1`):
       satisfies `isClassicShilnikovFocus` (`Delta < 0`, `lam1 > 0 > rho`, `sigma > 0`) AND
       has local divergence `tr(J) = -c2 > 15 > 0`, certifying `sigma > 15` (Cortes et al. p. 6).
    2. Upper-branch equilibrium `E = 9/2 = 4.5` (with `I0 in (-1.86, -1.85)`, on the branch of `HO2`):
       satisfies `isTameOppositeFocus` (`Delta < 0`, `lam1 < 0 < rho`, `sigma > 0`, hence `|lam1| < |rho|`),
       confirming the non-Shilnikov (tame) opposite-direction saddle-focus regime.
    3. Up-state equilibrium `E = 15/2 = 7.5` (with `I0 in (-1.08, -1.06)`, above `H1`):
       satisfies `isRouthHurwitz3` AND `cubicDisc < 0`, confirming a locally asymptotically stable
       focus-node with damped oscillations (mechanism of up-state quasi-oscillations, p. 5). -/
theorem solution_cortes2013_shilnikov_and_tame_foci_certified :
    let P := cortes2013Params
    let M3 := tmJacEq P 3
    let M45 := tmJacEq P (9 / 2)
    let M75 := tmJacEq P (15 / 2)
    (-177 / 100 < I0Eq P 3 ∧ I0Eq P 3 < -176 / 100 ∧
      isClassicShilnikovFocus (charC2 M3) (charC1 M3) (charC0 M3) ∧
      15 < -charC2 M3) ∧
    (-186 / 100 < I0Eq P (9 / 2) ∧ I0Eq P (9 / 2) < -185 / 100 ∧
      isTameOppositeFocus (charC2 M45) (charC1 M45) (charC0 M45)) ∧
    (-108 / 100 < I0Eq P (15 / 2) ∧ I0Eq P (15 / 2) < -106 / 100 ∧
      isRouthHurwitz3 (charC2 M75) (charC1 M75) (charC0 M75) ∧
      cubicDisc (charC2 M75) (charC1 M75) (charC0 M75) < 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: E = 3 (Classic Shilnikov saddle-focus with tr(J) > 15)
    obtain ⟨hgp_lo, hgp_hi⟩ := eqGainDeriv_bounds_3
    have hI0_rew : I0Eq cortes2013Params 3 =
        3 + (3 / 2 : ℝ) * Real.log (1 - Real.exp (-3 / (3 / 2))) - recDrive cortes2013Params 3 := by
      simp only [I0Eq, cortes2013Params]
      rw [log_exp_sub_one_eq (by norm_num) (by norm_num)]
    have ht_lo : (1353 / 10000 : ℝ) < Real.exp (-3 / (3 / 2 : ℝ)) := by
      simp only [eqGainDeriv, cortes2013Params] at hgp_hi; linarith
    have ht_hi : Real.exp (-3 / (3 / 2 : ℝ)) < (1354 / 10000 : ℝ) := by
      simp only [eqGainDeriv, cortes2013Params] at hgp_lo; linarith
    have hlog_b := log_one_sub_bounds (t := Real.exp (-3 / (3 / 2 : ℝ))) (by linarith) (by linarith)
    have hrec3 : recDrive cortes2013Params 3 = 30393 / 6680 := by
      simp only [recDrive, uEq, xEq, cortes2013Params]; norm_num
    have hI0_lo : -177 / 100 < I0Eq cortes2013Params 3 := by
      rw [hI0_rew, hrec3]
      have hdiv_ub := div_sq_le_of_le (t := Real.exp (-3 / (3 / 2 : ℝ))) (hi := 1354 / 10000)
        (by linarith) (le_of_lt ht_hi) (by norm_num)
      linarith [hlog_b.1, hdiv_ub]
    have hI0_hi : I0Eq cortes2013Params 3 < -176 / 100 := by
      rw [hI0_rew, hrec3]
      have hsq : (1353 / 10000 : ℝ) ^ 2 < (Real.exp (-3 / (3 / 2 : ℝ))) ^ 2 := by nlinarith
      linarith [hlog_b.2]
    have hu3 : uEq cortes2013Params 3 = 33 / 47 := by simp only [uEq, cortes2013Params]; norm_num
    have hx3 : xEq cortes2013Params 3 = 235 / 334 := by simp only [xEq, uEq, cortes2013Params]; norm_num
    have htau : cortes2013Params.tau = 13 / 1000 := rfl
    have htauD : cortes2013Params.tauD = 1 / 5 := rfl
    have htauF : cortes2013Params.tauF = 3 / 2 := rfl
    have hU : cortes2013Params.U = 3 / 10 := rfl
    have hJ : cortes2013Params.J = 307 / 100 := rfl
    have hc2_box : (-1529 / 100 : ℝ) < charC2 (tmJacEq cortes2013Params 3) ∧
        charC2 (tmJacEq cortes2013Params 3) < (-1527 / 100 : ℝ) := by
      rw [charC2_tmJacEq, hu3, hx3, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hc1_box : (-2267 / 100 : ℝ) < charC1 (tmJacEq cortes2013Params 3) ∧
        charC1 (tmJacEq cortes2013Params 3) < (-2257 / 100 : ℝ) := by
      rw [charC1_tmJacEq, hu3, hx3, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hc0_box : (-1264 / 10 : ℝ) < charC0 (tmJacEq cortes2013Params 3) ∧
        charC0 (tmJacEq cortes2013Params 3) < (-1262 / 10 : ℝ) := by
      rw [charC0_tmJacEq, hu3, hx3, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hbox := box_classic_shilnikov_3 hc2_box.1 hc2_box.2 hc1_box.1 hc1_box.2 hc0_box.1 hc0_box.2
    exact ⟨hI0_lo, hI0_hi, hbox.1, hbox.2⟩
  · -- Part 2: E = 9/2 = 4.5 (Tame opposite-direction saddle-focus)
    obtain ⟨hgp_lo, hgp_hi⟩ := eqGainDeriv_bounds_9_2
    have hI0_rew : I0Eq cortes2013Params (9 / 2) =
        9 / 2 + (3 / 2 : ℝ) * Real.log (1 - Real.exp (-(9 / 2) / (3 / 2))) - recDrive cortes2013Params (9 / 2) := by
      simp only [I0Eq, cortes2013Params]
      rw [log_exp_sub_one_eq (by norm_num) (by norm_num)]
    have ht_lo : (497 / 10000 : ℝ) < Real.exp (-(9 / 2) / (3 / 2 : ℝ)) := by
      simp only [eqGainDeriv, cortes2013Params] at hgp_hi; linarith
    have ht_hi : Real.exp (-(9 / 2) / (3 / 2 : ℝ)) < (498 / 10000 : ℝ) := by
      simp only [eqGainDeriv, cortes2013Params] at hgp_lo; linarith
    have hlog_b := log_one_sub_bounds (t := Real.exp (-(9 / 2) / (3 / 2 : ℝ))) (by linarith) (by linarith)
    have hrec45 : recDrive cortes2013Params (9 / 2) = 256959 / 40940 := by
      simp only [recDrive, uEq, xEq, cortes2013Params]; norm_num
    have hI0_lo : -186 / 100 < I0Eq cortes2013Params (9 / 2) := by
      rw [hI0_rew, hrec45]
      have hdiv_ub := div_sq_le_of_le (t := Real.exp (-(9 / 2) / (3 / 2 : ℝ))) (hi := 498 / 10000)
        (by linarith) (le_of_lt ht_hi) (by norm_num)
      linarith [hlog_b.1, hdiv_ub]
    have hI0_hi : I0Eq cortes2013Params (9 / 2) < -185 / 100 := by
      rw [hI0_rew, hrec45]
      have hsq : (497 / 10000 : ℝ) ^ 2 < (Real.exp (-(9 / 2) / (3 / 2 : ℝ))) ^ 2 := by nlinarith
      linarith [hlog_b.2]
    have hu45 : uEq cortes2013Params (9 / 2) = 93 / 121 := by simp only [uEq, cortes2013Params]; norm_num
    have hx45 : xEq cortes2013Params (9 / 2) = 1210 / 2047 := by simp only [xEq, uEq, cortes2013Params]; norm_num
    have htau : cortes2013Params.tau = 13 / 1000 := rfl
    have htauD : cortes2013Params.tauD = 1 / 5 := rfl
    have htauF : cortes2013Params.tauF = 3 / 2 := rfl
    have hU : cortes2013Params.U = 3 / 10 := rfl
    have hJ : cortes2013Params.J = 307 / 100 := rfl
    have hc2_box : (-1456 / 100 : ℝ) < charC2 (tmJacEq cortes2013Params (9 / 2)) ∧
        charC2 (tmJacEq cortes2013Params (9 / 2)) < (-1454 / 100 : ℝ) := by
      rw [charC2_tmJacEq, hu45, hx45, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hc1_box : (66 : ℝ) < charC1 (tmJacEq cortes2013Params (9 / 2)) ∧
        charC1 (tmJacEq cortes2013Params (9 / 2)) < (6609 / 100 : ℝ) := by
      rw [charC1_tmJacEq, hu45, hx45, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hc0_box : (7689 / 100 : ℝ) < charC0 (tmJacEq cortes2013Params (9 / 2)) ∧
        charC0 (tmJacEq cortes2013Params (9 / 2)) < (7703 / 100 : ℝ) := by
      rw [charC0_tmJacEq, hu45, hx45, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    exact ⟨hI0_lo, hI0_hi, box_tame_opposite_45 hc2_box.1 hc2_box.2 hc1_box.1 hc1_box.2 hc0_box.1 hc0_box.2⟩
  · -- Part 3: E = 15/2 = 7.5 (Stable damped-oscillatory up-state focus-node)
    obtain ⟨hgp_lo, hgp_hi⟩ := eqGainDeriv_bounds_15_2
    have hI0_rew : I0Eq cortes2013Params (15 / 2) =
        15 / 2 + (3 / 2 : ℝ) * Real.log (1 - Real.exp (-(15 / 2) / (3 / 2))) - recDrive cortes2013Params (15 / 2) := by
      simp only [I0Eq, cortes2013Params]
      rw [log_exp_sub_one_eq (by norm_num) (by norm_num)]
    have ht_lo : (67 / 10000 : ℝ) < Real.exp (-(15 / 2) / (3 / 2 : ℝ)) := by
      simp only [eqGainDeriv, cortes2013Params] at hgp_hi; linarith
    have ht_hi : Real.exp (-(15 / 2) / (3 / 2 : ℝ)) < (68 / 10000 : ℝ) := by
      simp only [eqGainDeriv, cortes2013Params] at hgp_lo; linarith
    have hlog_b := log_one_sub_bounds (t := Real.exp (-(15 / 2) / (3 / 2 : ℝ))) (by linarith) (by linarith)
    have hrec75 : recDrive cortes2013Params (15 / 2) = 19341 / 2260 := by
      simp only [recDrive, uEq, xEq, cortes2013Params]; norm_num
    have hI0_lo : -108 / 100 < I0Eq cortes2013Params (15 / 2) := by
      rw [hI0_rew, hrec75]
      have hdiv_ub := div_sq_le_of_le (t := Real.exp (-(15 / 2) / (3 / 2 : ℝ))) (hi := 68 / 10000)
        (by linarith) (le_of_lt ht_hi) (by norm_num)
      linarith [hlog_b.1, hdiv_ub]
    have hI0_hi : I0Eq cortes2013Params (15 / 2) < -106 / 100 := by
      rw [hI0_rew, hrec75]
      have hsq : (67 / 10000 : ℝ) ^ 2 < (Real.exp (-(15 / 2) / (3 / 2 : ℝ))) ^ 2 := by nlinarith
      linarith [hlog_b.2]
    have hu75 : uEq cortes2013Params (15 / 2) = 21 / 25 := by simp only [uEq, cortes2013Params]; norm_num
    have hx75 : xEq cortes2013Params (15 / 2) = 50 / 113 := by simp only [xEq, uEq, cortes2013Params]; norm_num
    have htau : cortes2013Params.tau = 13 / 1000 := rfl
    have htauD : cortes2013Params.tauD = 1 / 5 := rfl
    have htauF : cortes2013Params.tauF = 3 / 2 := rfl
    have hU : cortes2013Params.U = 3 / 10 := rfl
    have hJ : cortes2013Params.J = 307 / 100 := rfl
    have hc2_box : (395 / 100 : ℝ) < charC2 (tmJacEq cortes2013Params (15 / 2)) ∧
        charC2 (tmJacEq cortes2013Params (15 / 2)) < (397 / 100 : ℝ) := by
      rw [charC2_tmJacEq, hu75, hx75, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hc1_box : (3989 / 10 : ℝ) < charC1 (tmJacEq cortes2013Params (15 / 2)) ∧
        charC1 (tmJacEq cortes2013Params (15 / 2)) < (3991 / 10 : ℝ) := by
      rw [charC1_tmJacEq, hu75, hx75, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hc0_box : (10769 / 10 : ℝ) < charC0 (tmJacEq cortes2013Params (15 / 2)) ∧
        charC0 (tmJacEq cortes2013Params (15 / 2)) < (10772 / 10 : ℝ) := by
      rw [charC0_tmJacEq, hu75, hx75, htau, htauD, htauF, hU, hJ]
      constructor <;> linarith [hgp_lo, hgp_hi]
    have hbox := box_stable_focus_75 hc2_box.1 hc2_box.2 hc1_box.1 hc1_box.2 hc0_box.1 hc0_box.2
    exact ⟨hI0_lo, hI0_hi, hbox.1, hbox.2⟩

/-- Helper: on [18/5, 15/4], dI0Eq < 0 for Cortes et al. (2013) parameters. -/
private lemma cortes2013_dI0_neg_on_H2_bracket :
    ∀ E, 18 / 5 ≤ E → E ≤ 15 / 4 → dI0Eq cortes2013Params E < 0 := by
  intro E hE_lo hE_hi
  set P := cortes2013Params
  have hred := solution_equilibrium_reduction_and_ei_balance P
  obtain ⟨hgp1_lo, _⟩ := eqGainDeriv_bounds_18_5
  have htauF : P.tauF = 3 / 2 := rfl
  have hUval : P.U = 3 / 10 := rfl
  have hJval : P.J = 307 / 100 := rfl
  have hgp_ge : (9092 / 10000 : ℝ) < eqGainDeriv P E := by
    have hexp_le : Real.exp (-E / P.alpha) ≤ Real.exp (-(18 / 5) / P.alpha) := by
      apply Real.exp_le_exp.mpr
      simp only [P, cortes2013Params]; linarith
    simp only [eqGainDeriv] at hgp1_lo ⊢
    linarith
  have hinv_lt : 1 / eqGainDeriv P E < 10000 / 9092 := by
    have := one_div_lt_one_div_of_lt (by norm_num) hgp_ge; linarith
  have hu_hi : uEq P E ≤ uEq P (15 / 4) := uEq_mono P (by linarith) hE_hi
  have hu_lo : 0 < uEq P E := (hred.2.1 E (by linarith)).1 |> lt_trans P.hU_pos
  have hq_le : uEq P E * E ≤ uEq P (15 / 4) * (15 / 4) :=
    mul_le_mul hu_hi hE_hi (by linarith) (le_trans (le_of_lt hu_lo) hu_hi)
  have hden_x_le : 1 + P.tauD * (uEq P E * E) ≤ 1 + P.tauD * (uEq P (15 / 4) * (15 / 4)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_le (le_of_lt P.htauD))
  have hden_x_pos : 0 < 1 + P.tauD * (uEq P E * E) := by have hD := P.htauD; positivity
  have hden_u_ge : 1 + P.U * P.tauF * (18 / 5) ≤ 1 + P.U * P.tauF * E := by
    rw [hUval, htauF]; linarith
  have hdq_ge : 1 - (1 - P.U) / (1 + P.U * P.tauF * (18 / 5)) ^ 2 ≤
      1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 := by
    have hbase_nn : 0 ≤ 1 + P.U * P.tauF * (18 / 5) := by rw [hUval, htauF]; norm_num
    have hsq : (1 + P.U * P.tauF * (18 / 5)) ^ 2 ≤ (1 + P.U * P.tauF * E) ^ 2 :=
      pow_le_pow_left₀ hbase_nn hden_u_ge 2
    have h1U : 0 ≤ 1 - P.U := by linarith [P.hU_lt_one]
    have hdiv := div_le_div_of_nonneg_left h1U
      (by rw [hUval, htauF]; positivity) hsq
    exact sub_le_sub_left hdiv 1
  have hdRec_ge : P.J * (1 - (1 - P.U) / (1 + P.U * P.tauF * (18 / 5)) ^ 2) /
      (1 + P.tauD * (uEq P (15 / 4) * (15 / 4))) ^ 2 ≤ dRecDrive P E := by
    simp only [dRecDrive]
    have hnum_nn : 0 ≤ P.J * (1 - (1 - P.U) / (1 + P.U * P.tauF * (18 / 5)) ^ 2) := by
      rw [hJval, hUval, htauF]; norm_num
    have hsq_le : (1 + P.tauD * (uEq P E * E)) ^ 2 ≤ (1 + P.tauD * (uEq P (15 / 4) * (15 / 4))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hden_x_pos) hden_x_le 2
    calc P.J * (1 - (1 - P.U) / (1 + P.U * P.tauF * (18 / 5)) ^ 2) /
          (1 + P.tauD * (uEq P (15 / 4) * (15 / 4))) ^ 2
        ≤ P.J * (1 - (1 - P.U) / (1 + P.U * P.tauF * (18 / 5)) ^ 2) /
          (1 + P.tauD * (uEq P E * E)) ^ 2 :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hsq_le
      _ ≤ P.J * (1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2) /
          (1 + P.tauD * (uEq P E * E)) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdq_ge (le_of_lt P.hJ)) (by positivity)
  have hnum_gt : (114 / 100 : ℝ) < P.J * (1 - (1 - P.U) / (1 + P.U * P.tauF * (18 / 5)) ^ 2) /
      (1 + P.tauD * (uEq P (15 / 4) * (15 / 4))) ^ 2 := by
    simp only [uEq, P, cortes2013Params]; norm_num
  have hlt_cmp : 1 / eqGainDeriv P E < dRecDrive P E :=
    lt_trans (lt_trans hinv_lt (by norm_num)) (lt_of_lt_of_le hnum_gt hdRec_ge)
  exact sub_neg.mpr hlt_cmp

/-- Helper: on [18/5, 15/4], charC2 < 0 for Cortes et al. (2013) parameters. -/
private lemma cortes2013_c2_neg_on_H2_bracket :
    ∀ E, 18 / 5 ≤ E → E ≤ 15 / 4 → charC2 (tmJacEq cortes2013Params E) < 0 := by
  intro E hlo hhi
  set P := cortes2013Params
  have hred := solution_equilibrium_reduction_and_ei_balance P
  obtain ⟨hgp1_lo, _⟩ := eqGainDeriv_bounds_18_5
  have htau : P.tau = 13 / 1000 := rfl
  have htauD : P.tauD = 1 / 5 := rfl
  have htauF : P.tauF = 3 / 2 := rfl
  have hUval : P.U = 3 / 10 := rfl
  have hJval : P.J = 307 / 100 := rfl
  have hgp_ge : (9092 / 10000 : ℝ) < eqGainDeriv P E := by
    have hexp_le : Real.exp (-E / P.alpha) ≤ Real.exp (-(18 / 5) / P.alpha) := by
      apply Real.exp_le_exp.mpr
      simp only [P, cortes2013Params]; linarith
    simp only [eqGainDeriv] at hgp1_lo ⊢; linarith
  have hu_ge : uEq P (18 / 5) ≤ uEq P E := uEq_mono P (by norm_num) hlo
  have hu_le : uEq P E ≤ uEq P (15 / 4) := uEq_mono P (by linarith) hhi
  have hu_lt1 : uEq P E < 1 := (hred.2.1 E (by linarith)).2.1
  have hu_pos : 0 < uEq P E := lt_trans P.hU_pos (hred.2.1 E (by linarith)).1
  have hu_154 : uEq P (15 / 4) = 159 / 215 := by simp only [uEq, P, cortes2013Params]; norm_num
  have hx_ge : 1 / (1 + P.tauD * (159 / 215) * (15 / 4)) ≤ xEq P E := by
    simp only [xEq]
    apply one_div_le_one_div_of_le (by have hD := P.htauD; positivity)
    rw [htauD]
    nlinarith
  have hux_ge : uEq P (18 / 5) * (1 / (1 + P.tauD * (159 / 215) * (15 / 4))) ≤
      uEq P E * xEq P E :=
    mul_le_mul hu_ge hx_ge (by rw [htauD]; norm_num) (le_of_lt hu_pos)
  have hux_val : (47 / 100 : ℝ) < uEq P (18 / 5) * (1 / (1 + P.tauD * (159 / 215) * (15 / 4))) := by
    simp only [uEq, P, cortes2013Params]; norm_num
  have hgp_ux : (9092 / 10000 : ℝ) * (47 / 100) < eqGainDeriv P E * (uEq P E * xEq P E) := by
    nlinarith
  rw [charC2_tmJacEq, hJval, htau, htauD, htauF, hUval]
  have hassoc : eqGainDeriv P E * (307 / 100) * uEq P E * xEq P E =
      (307 / 100) * (eqGainDeriv P E * (uEq P E * xEq P E)) := by ring
  rw [hassoc]
  nlinarith

/-- Helper: I0Eq(18/5) < -1.844 for Cortes et al. (2013) parameters. -/
private lemma cortes2013_I0_18_5_lt : I0Eq cortes2013Params (18 / 5) < -1844 / 1000 := by
  set P := cortes2013Params
  obtain ⟨he1, he2⟩ := exp_one_bounds
  obtain ⟨hgp1_lo, _⟩ := eqGainDeriv_bounds_18_5
  have hI0_rew : I0Eq P (18 / 5) =
      18 / 5 + (3 / 2 : ℝ) * Real.log (1 - Real.exp (-(18 / 5) / (3 / 2))) - recDrive P (18 / 5) := by
    simp only [I0Eq, P, cortes2013Params]
    rw [log_exp_sub_one_eq (by norm_num) (by norm_num)]
  have ht_lo : (9071 / 100000 : ℝ) < Real.exp (-(18 / 5) / (3 / 2 : ℝ)) := by
    have h12_hi : (Real.exp 1) ^ 12 < (162762 : ℝ) := by
      have hlt := pow_lt_pow_left₀ he2 (le_of_lt (Real.exp_pos 1)) (show 12 ≠ 0 by norm_num)
      have hnum : (271829 / 100000 : ℝ) ^ 12 < (162762 : ℝ) := by norm_num
      linarith
    have h12_lo : (162753 : ℝ) < (Real.exp 1) ^ 12 := by
      have hlt := pow_lt_pow_left₀ he1 (by norm_num) (show 12 ≠ 0 by norm_num)
      have hnum : (162753 : ℝ) < (271828 / 100000 : ℝ) ^ 12 := by norm_num
      linarith
    have hexp := exp_rat_bounds_pos (p := 12) (q := 5) (lo := 11023 / 1000) (hi := 11024 / 1000)
      (by norm_num) (by norm_num)
      (by norm_num at h12_lo ⊢; linarith) (by norm_num at h12_hi ⊢; linarith)
    have hneg := exp_neg_from_pos (by norm_num) hexp.1 hexp.2
    have harg : (-(18 / 5 : ℝ) / (3 / 2 : ℝ)) = -((12 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
    rw [harg]
    linarith [hneg.1]
  have ht_hi : Real.exp (-(18 / 5) / (3 / 2 : ℝ)) < (908 / 10000 : ℝ) := by
    simp only [eqGainDeriv, cortes2013Params] at hgp1_lo; linarith
  have hlog_b := log_one_sub_bounds (t := Real.exp (-(18 / 5) / (3 / 2 : ℝ))) (by linarith) (by linarith)
  have hrec_val : recDrive P (18 / 5) = 132624 / 25015 := by
    simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
  rw [hI0_rew, hrec_val]
  have hsq : (9071 / 100000 : ℝ) ^ 2 < (Real.exp (-(18 / 5) / (3 / 2 : ℝ))) ^ 2 := by nlinarith
  linarith [hlog_b.2]

/-- Helper for Theorem 7: existence of the lower/middle Hopf bifurcation H2 in (18/5, 15/4)
    with strictly positive c1 = omega^2 > 0 and I0(H2) < -1.844 < -1.84. -/
private lemma cortes2013_H2_bracket :
    let P := cortes2013Params
    ∃ E_h2, 18 / 5 < E_h2 ∧ E_h2 < 15 / 4 ∧
      hopfQty (charC2 (tmJacEq P E_h2)) (charC1 (tmJacEq P E_h2)) (charC0 (tmJacEq P E_h2)) = 0 ∧
      0 < charC1 (tmJacEq P E_h2) ∧
      I0Eq P E_h2 < -1844 / 1000 := by
  dsimp only
  set P := cortes2013Params
  have hred := solution_equilibrium_reduction_and_ei_balance P
  obtain ⟨hgp1_lo, hgp1_hi⟩ := eqGainDeriv_bounds_18_5
  obtain ⟨hgp2_lo, hgp2_hi⟩ := eqGainDeriv_bounds_15_4
  have htau : P.tau = 13 / 1000 := rfl
  have htauD : P.tauD = 1 / 5 := rfl
  have htauF : P.tauF = 3 / 2 := rfl
  have hUval : P.U = 3 / 10 := rfl
  have hJval : P.J = 307 / 100 := rfl
  have hH_left : 0 < hopfQty (charC2 (tmJacEq P (18 / 5)))
      (charC1 (tmJacEq P (18 / 5))) (charC0 (tmJacEq P (18 / 5))) := by
    have hu1 : uEq P (18 / 5) = 96 / 131 := by simp only [uEq, P, cortes2013Params]; norm_num
    have hx1 : xEq P (18 / 5) = 3275 / 5003 := by simp only [xEq, uEq, P, cortes2013Params]; norm_num
    have hc2 : (-1671 / 100 : ℝ) < charC2 (tmJacEq P (18 / 5)) ∧
        charC2 (tmJacEq P (18 / 5)) < (-1669 / 100 : ℝ) := by
      rw [charC2_tmJacEq, hu1, hx1, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp1_lo, hgp1_hi]
    have hc1 : (-3 / 10 : ℝ) < charC1 (tmJacEq P (18 / 5)) ∧
        charC1 (tmJacEq P (18 / 5)) < (-2 / 10 : ℝ) := by
      rw [charC1_tmJacEq, hu1, hx1, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp1_lo, hgp1_hi]
    have hc0 : (-762 / 10 : ℝ) < charC0 (tmJacEq P (18 / 5)) ∧
        charC0 (tmJacEq P (18 / 5)) < (-760 / 10 : ℝ) := by
      rw [charC0_tmJacEq, hu1, hx1, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp1_lo, hgp1_hi]
    simp only [hopfQty]; nlinarith [hc2.1, hc2.2, hc1.1, hc1.2, hc0.1, hc0.2]
  have hH_right : hopfQty (charC2 (tmJacEq P (15 / 4)))
      (charC1 (tmJacEq P (15 / 4))) (charC0 (tmJacEq P (15 / 4))) < 0 := by
    have hu2 : uEq P (15 / 4) = 159 / 215 := by simp only [uEq, P, cortes2013Params]; norm_num
    have hx2 : xEq P (15 / 4) = 860 / 1337 := by simp only [xEq, uEq, P, cortes2013Params]; norm_num
    have hc2 : (-1664 / 100 : ℝ) < charC2 (tmJacEq P (15 / 4)) ∧
        charC2 (tmJacEq P (15 / 4)) < (-1662 / 100 : ℝ) := by
      rw [charC2_tmJacEq, hu2, hx2, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp2_lo, hgp2_hi]
    have hc1 : (84 / 10 : ℝ) < charC1 (tmJacEq P (15 / 4)) ∧
        charC1 (tmJacEq P (15 / 4)) < (86 / 10 : ℝ) := by
      rw [charC1_tmJacEq, hu2, hx2, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp2_lo, hgp2_hi]
    have hc0 : (-569 / 10 : ℝ) < charC0 (tmJacEq P (15 / 4)) ∧
        charC0 (tmJacEq P (15 / 4)) < (-566 / 10 : ℝ) := by
      rw [charC0_tmJacEq, hu2, hx2, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp2_lo, hgp2_hi]
    simp only [hopfQty]; nlinarith [hc2.1, hc2.2, hc1.1, hc1.2, hc0.1, hc0.2]
  have hmem : (0 : ℝ) ∈ (fun E => hopfQty (charC2 (tmJacEq P E)) (charC1 (tmJacEq P E))
      (charC0 (tmJacEq P E))) '' Set.Icc (18 / 5) (15 / 4) :=
    intermediate_value_Icc' (by norm_num)
      ((continuousOn_hopfQty_tmJacEq P).mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
      ⟨le_of_lt hH_right, le_of_lt hH_left⟩
  obtain ⟨E_h2, ⟨hlo, hhi⟩, hHz⟩ := hmem
  have hgt : 18 / 5 < E_h2 := lt_of_le_of_ne hlo (fun h => by rw [← h] at hHz; linarith)
  have hlt : E_h2 < 15 / 4 := lt_of_le_of_ne hhi (fun h => by rw [h] at hHz; linarith)
  have hc0_h2_neg : charC0 (tmJacEq P E_h2) < 0 :=
    neg_lt_zero.mpr ((solution_jacobian_determinant_fold_identity P (by linarith)).2.2.1.mpr
      (cortes2013_dI0_neg_on_H2_bracket E_h2 hlo hhi))
  have hc2_h2_neg : charC2 (tmJacEq P E_h2) < 0 :=
    cortes2013_c2_neg_on_H2_bracket E_h2 hlo hhi
  have hc1_h2_pos : 0 < charC1 (tmJacEq P E_h2) := by
    simp only [hopfQty] at hHz
    nlinarith
  have hI0_h2_lt : I0Eq P E_h2 < -1844 / 1000 := by
    have hI0_le : I0Eq P E_h2 < I0Eq P (18 / 5) := by
      obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (I0Eq P) hgt
        (fun e he => (hred.2.2.2.1 e (by linarith [he.1])).2.1.continuousAt.continuousWithinAt)
        (fun e he => (hred.2.2.2.1 e (by linarith [he.1])).2.1.differentiableAt.differentiableWithinAt)
      rw [(hred.2.2.2.1 c (by linarith [hc_mem.1])).2.1.deriv] at hc
      have hd_neg : dI0Eq P c < 0 :=
        cortes2013_dI0_neg_on_H2_bracket c (le_of_lt hc_mem.1) (le_trans (le_of_lt hc_mem.2) hhi)
      have hslope_neg : (I0Eq P E_h2 - I0Eq P (18 / 5)) / (E_h2 - 18 / 5) < 0 := by linarith
      have hmul := mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hgt)
      rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hgt))] at hmul
      linarith
    linarith [cortes2013_I0_18_5_lt]
  exact ⟨E_h2, hgt, hlt, hHz, hc1_h2_pos, hI0_h2_lt⟩

/-- Helper for Theorem 7: existence of the upper Hopf bifurcation H1 in (36/5, 15/2)
    with strictly positive c1 = omega^2 > 0. -/
private lemma cortes2013_H1_bracket :
    let P := cortes2013Params
    ∃ E_h1, 36 / 5 < E_h1 ∧ E_h1 < 15 / 2 ∧
      hopfQty (charC2 (tmJacEq P E_h1)) (charC1 (tmJacEq P E_h1)) (charC0 (tmJacEq P E_h1)) = 0 ∧
      0 < charC1 (tmJacEq P E_h1) := by
  dsimp only
  set P := cortes2013Params
  have hred := solution_equilibrium_reduction_and_ei_balance P
  have hcert := solution_cortes2013_shilnikov_and_tame_foci_certified
  obtain ⟨hgp3_lo, hgp3_hi⟩ := eqGainDeriv_bounds_36_5
  have htau : P.tau = 13 / 1000 := rfl
  have htauD : P.tauD = 1 / 5 := rfl
  have htauF : P.tauF = 3 / 2 := rfl
  have hUval : P.U = 3 / 10 := rfl
  have hJval : P.J = 307 / 100 := rfl
  have hH_left : hopfQty (charC2 (tmJacEq P (36 / 5)))
      (charC1 (tmJacEq P (36 / 5))) (charC0 (tmJacEq P (36 / 5))) < 0 := by
    have hu3 : uEq P (36 / 5) = 177 / 212 := by simp only [uEq, P, cortes2013Params]; norm_num
    have hx3 : xEq P (36 / 5) = 1325 / 2918 := by simp only [xEq, uEq, P, cortes2013Params]; norm_num
    have hc2 : (196 / 100 : ℝ) < charC2 (tmJacEq P (36 / 5)) ∧
        charC2 (tmJacEq P (36 / 5)) < (198 / 100 : ℝ) := by
      rw [charC2_tmJacEq, hu3, hx3, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp3_lo, hgp3_hi]
    have hc1 : (3626 / 10 : ℝ) < charC1 (tmJacEq P (36 / 5)) ∧
        charC1 (tmJacEq P (36 / 5)) < (3628 / 10 : ℝ) := by
      rw [charC1_tmJacEq, hu3, hx3, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp3_lo, hgp3_hi]
    have hc0 : (9496 / 10 : ℝ) < charC0 (tmJacEq P (36 / 5)) ∧
        charC0 (tmJacEq P (36 / 5)) < (9499 / 10 : ℝ) := by
      rw [charC0_tmJacEq, hu3, hx3, htau, htauD, htauF, hUval, hJval]
      constructor <;> linarith [hgp3_lo, hgp3_hi]
    simp only [hopfQty]; nlinarith [hc2.1, hc2.2, hc1.1, hc1.2, hc0.1, hc0.2]
  have hH_right : 0 < hopfQty (charC2 (tmJacEq P (15 / 2)))
      (charC1 (tmJacEq P (15 / 2))) (charC0 (tmJacEq P (15 / 2))) := hcert.2.2.2.2.1.2.2
  have hmem : (0 : ℝ) ∈ (fun E => hopfQty (charC2 (tmJacEq P E)) (charC1 (tmJacEq P E))
      (charC0 (tmJacEq P E))) '' Set.Icc (36 / 5) (15 / 2) :=
    intermediate_value_Icc (by norm_num)
      ((continuousOn_hopfQty_tmJacEq P).mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
      ⟨le_of_lt hH_left, le_of_lt hH_right⟩
  obtain ⟨E_h1, ⟨hlo, hhi⟩, hHz⟩ := hmem
  have hgt : 36 / 5 < E_h1 := lt_of_le_of_ne hlo (fun h => by rw [← h] at hHz; linarith)
  have hlt : E_h1 < 15 / 2 := lt_of_le_of_ne hhi (fun h => by rw [h] at hHz; linarith)
  have hu_ge : uEq P (36 / 5) ≤ uEq P E_h1 := uEq_mono P (by norm_num) hlo
  have hu_lt1 : uEq P E_h1 < 1 := (hred.2.1 E_h1 (by linarith)).2.1
  have hu_pos : 0 < uEq P E_h1 := lt_trans P.hU_pos (hred.2.1 E_h1 (by linarith)).1
  have hq_ge : uEq P (36 / 5) * (36 / 5) ≤ uEq P E_h1 * E_h1 :=
    mul_le_mul hu_ge hlo (by norm_num) (le_of_lt hu_pos)
  have hgp_lt1 : eqGainDeriv P E_h1 < 1 := by
    simp only [eqGainDeriv]; linarith [Real.exp_pos (-E_h1 / P.alpha)]
  have hgp_pos : 0 < eqGainDeriv P E_h1 := by
    simp only [eqGainDeriv]
    have : Real.exp (-E_h1 / P.alpha) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) P.halpha)
    linarith
  have hc0_pos : 0 < charC0 (tmJacEq P E_h1) := by
    have hd_pos : 0 < dI0Eq P E_h1 := by
      have hinv_gt1 : 1 < 1 / eqGainDeriv P E_h1 := (one_lt_div hgp_pos).mpr hgp_lt1
      have hdq_lt1 : 1 - (1 - P.U) / (1 + P.U * P.tauF * E_h1) ^ 2 < 1 := by
        have : 0 < (1 - P.U) / (1 + P.U * P.tauF * E_h1) ^ 2 := by
          have h1U : 0 < 1 - P.U := by linarith [P.hU_lt_one]
          have hU := P.hU_pos; have hF := P.htauF; positivity
        linarith
      have hdx_ge : (1 + P.tauD * (uEq P (36 / 5) * (36 / 5))) ^ 2 ≤
          (1 + P.tauD * (uEq P E_h1 * E_h1)) ^ 2 := by
        have hnn : 0 ≤ 1 + P.tauD * (uEq P (36 / 5) * (36 / 5)) := by
          simp only [uEq, P, cortes2013Params]; norm_num
        exact pow_le_pow_left₀ hnn
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_ge (le_of_lt P.htauD))) 2
      have hdx_gt_J : P.J < (1 + P.tauD * (uEq P (36 / 5) * (36 / 5))) ^ 2 := by
        simp only [uEq, P, cortes2013Params]; norm_num
      have hdRec_lt1 : dRecDrive P E_h1 < 1 := by
        simp only [dRecDrive]
        rw [div_lt_one (by have hD := P.htauD; positivity)]
        nlinarith [P.hJ]
      simp only [dI0Eq]; linarith
    exact neg_pos.mpr ((solution_jacobian_determinant_fold_identity P (by linarith)).2.2.2.mpr hd_pos)
  have hc2_pos : 0 < charC2 (tmJacEq P E_h1) := by
    have hu_le : uEq P E_h1 ≤ uEq P (15 / 2) := uEq_mono P (by linarith) hhi
    have hu_75 : uEq P (15 / 2) = 21 / 25 := by simp only [uEq, P, cortes2013Params]; norm_num
    have hux_le : uEq P E_h1 * xEq P E_h1 ≤ (21 / 25) / (1 + P.tauD * (21 / 25) * (36 / 5)) := by
      simp only [xEq]
      have hrew : uEq P E_h1 * (1 / (1 + P.tauD * uEq P E_h1 * E_h1)) =
          uEq P E_h1 / (1 + P.tauD * uEq P E_h1 * E_h1) := by ring
      rw [hrew, div_le_div_iff₀ (by have hD := P.htauD; positivity) (by rw [htauD]; norm_num)]
      rw [htauD]
      nlinarith [hu_le, hu_75, hu_pos, hlo]
    have hq_val : 6 < uEq P (36 / 5) * (36 / 5) := by
      simp only [uEq, P, cortes2013Params]; norm_num
    rw [charC2_tmJacEq, hJval, htau, htauD, htauF, hUval]
    rw [htauD] at hux_le
    have hux_nn : 0 ≤ uEq P E_h1 * xEq P E_h1 := by
      have := (hred.2.1 E_h1 (by linarith)).2.2.1; positivity
    have hgp_ux : eqGainDeriv P E_h1 * (uEq P E_h1 * xEq P E_h1) ≤
        (21 / 25 : ℝ) / (1 + (1 / 5) * (21 / 25) * (36 / 5)) := by
      nlinarith
    have hassoc : eqGainDeriv P E_h1 * (307 / 100) * uEq P E_h1 * xEq P E_h1 =
        (307 / 100) * (eqGainDeriv P E_h1 * (uEq P E_h1 * xEq P E_h1)) := by ring
    rw [hassoc]
    nlinarith
  have hc1_pos : 0 < charC1 (tmJacEq P E_h1) := by
    simp only [hopfQty] at hHz
    nlinarith
  exact ⟨E_h1, hgt, hlt, hHz, hc1_pos⟩

/-- Solution 7 (Rigorous IVT Existence of Multistability, Both Saddle-Nodes SN1/SN2,
    and Both Subcritical Hopf Bifurcations H1/H2 — Including Precision Audit of H2 < -1.844 < -1.84):
    At `cortes2013Params` (`J = 3.07`):
    1. Multistability at `I0 = -1.76` (Fig. 5 parameter near `HO1`): there exist three distinct
       coexisting equilibria `E_down in (3/10, 3/2)`, `E_mid in (3/2, 9/2)`, `E_up in (9/2, 6)`.
    2. Both saddle-node bifurcations exist rigorously: `E_SN1 in (3/4, 3/2)` and `E_SN2 in (3, 9/2)`
       with `det (tmJacEq P E_SN) = 0`.
    3. Both Hopf bifurcations exist rigorously with strictly positive `c1 = omega^2 > 0`:
       - Lower/middle Hopf `E_H2 in (18/5, 15/4)` with `hopfQty = 0`, `c1 > 0`, AND
         `I0Eq P E_H2 < -1844 / 1000 < -184 / 100` (certifying that for Table S1 parameters the
         exact lower Hopf lies at `-1.8501...`, strictly below the paper's printed `-1.84`).
       - Upper Hopf `E_H1 in (36/5, 15/2)` with `hopfQty = 0`, `c1 > 0`. -/
theorem solution_cortes2013_multistability_and_bifurcation_brackets :
    let P := cortes2013Params
    -- 1. Three distinct coexisting equilibria at I0 = -1.76
    (∃ E1 E2 E3,
      3 / 10 < E1 ∧ E1 < 3 / 2 ∧
      3 / 2 < E2 ∧ E2 < 9 / 2 ∧
      9 / 2 < E3 ∧ E3 < 6 ∧
      isEquilibrium P (-44 / 25) E1 (xEq P E1) (uEq P E1) ∧
      isEquilibrium P (-44 / 25) E2 (xEq P E2) (uEq P E2) ∧
      isEquilibrium P (-44 / 25) E3 (xEq P E3) (uEq P E3)) ∧
    -- 2. Existence of both saddle-node folds SN1 and SN2
    (∃ E_sn1, 3 / 4 < E_sn1 ∧ E_sn1 < 3 / 2 ∧ (tmJacEq P E_sn1).det = 0) ∧
    (∃ E_sn2, 3 < E_sn2 ∧ E_sn2 < 9 / 2 ∧ (tmJacEq P E_sn2).det = 0) ∧
    -- 3. Existence of both Hopf bifurcations H2 (with I0 < -1.844 < -1.84 audit) and H1
    (∃ E_h2, 18 / 5 < E_h2 ∧ E_h2 < 15 / 4 ∧
      hopfQty (charC2 (tmJacEq P E_h2)) (charC1 (tmJacEq P E_h2)) (charC0 (tmJacEq P E_h2)) = 0 ∧
      0 < charC1 (tmJacEq P E_h2) ∧
      I0Eq P E_h2 < -1844 / 1000) ∧
    (∃ E_h1, 36 / 5 < E_h1 ∧ E_h1 < 15 / 2 ∧
      hopfQty (charC2 (tmJacEq P E_h1)) (charC1 (tmJacEq P E_h1)) (charC0 (tmJacEq P E_h1)) = 0 ∧
      0 < charC1 (tmJacEq P E_h1)) := by
  dsimp only
  set P := cortes2013Params
  have hred := solution_equilibrium_reduction_and_ei_balance P
  have hcont_I0 : ContinuousOn (I0Eq P) (Set.Ioi 0) := fun E hE =>
    (hred.2.2.2.1 E hE).2.1.continuousAt.continuousWithinAt
  have hcert := solution_cortes2013_shilnikov_and_tame_foci_certified
  obtain ⟨he1, he2⟩ := exp_one_bounds
  -- Useful endpoint values of I0Eq:
  have hI0_03 : I0Eq P (3 / 10) < -44 / 25 := by
    have hexp_15 : Real.exp ((1 : ℕ) / (5 : ℕ)) < (5 / 4 : ℝ) := by
      refine (exp_rat_bounds_pos (p := 1) (q := 5) (lo := 1) (hi := 5 / 4)
        (by norm_num) (by norm_num)
        (by simp only [one_pow, pow_one]; linarith)
        (by simp only [pow_one]; norm_num at he2 ⊢; linarith)).2
    have hexp_65 : Real.exp ((6 : ℕ) / (5 : ℕ)) < 4 := by
      have h6_hi : (Real.exp 1) ^ 6 < 4 ^ 5 := by
        have hlt := pow_lt_pow_left₀ he2 (le_of_lt (Real.exp_pos 1)) (show 6 ≠ 0 by norm_num)
        have hnum : (271829 / 100000 : ℝ) ^ 6 < 4 ^ 5 := by norm_num
        linarith
      exact (exp_rat_bounds_pos (p := 6) (q := 5) (lo := 1) (hi := 4)
        (by norm_num) (by norm_num)
        (by have h1 : (1 : ℝ) < Real.exp 1 := by linarith
            have := pow_lt_pow_left₀ h1 (by norm_num) (show 6 ≠ 0 by norm_num)
            simp only [one_pow] at this ⊢; exact this) h6_hi).2
    have hlog_lt : Real.log (Real.exp ((3 / 10 : ℝ) / (3 / 2)) - 1) < -6 / 5 := by
      have harg : ((3 / 10 : ℝ) / (3 / 2)) = ((1 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
      rw [harg]
      have hpos : 0 < Real.exp ((1 : ℕ) / (5 : ℕ)) - 1 := by
        have : 1 < Real.exp ((1 : ℕ) / (5 : ℕ)) := Real.one_lt_exp_iff.mpr (by norm_num)
        linarith
      rw [Real.log_lt_iff_lt_exp hpos]
      have hinv : (1 / 4 : ℝ) < Real.exp (-6 / 5) := by
        have hneg : Real.exp (-((6 : ℕ) / (5 : ℕ) : ℝ)) = 1 / Real.exp ((6 : ℕ) / (5 : ℕ)) := by
          rw [Real.exp_neg, one_div]
        have harg2 : (-6 / 5 : ℝ) = -((6 : ℕ) / (5 : ℕ) : ℝ) := by norm_num
        rw [harg2, hneg]
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) hexp_65
      linarith
    have hrec_pos : 0 < recDrive P (3 / 10) := (hred.2.1 (3 / 10) (by norm_num)).2.2.2.2.1
    simp only [I0Eq, P, cortes2013Params] at hrec_pos ⊢
    linarith
  have hI0_15 : -44 / 25 < I0Eq P (3 / 2) := by
    have hexp_12 : Real.exp ((1 : ℕ) / (2 : ℕ)) < (165 / 100 : ℝ) :=
      (exp_rat_bounds_pos (p := 1) (q := 2) (lo := 1) (hi := 165 / 100)
        (by norm_num) (by norm_num)
        (by simp only [one_pow, pow_one]; linarith)
        (by simp only [pow_one]; norm_num at he2 ⊢; linarith)).2
    have hlog_gt : (1 / 2 : ℝ) < Real.log (Real.exp ((3 / 2 : ℝ) / (3 / 2)) - 1) := by
      have harg : ((3 / 2 : ℝ) / (3 / 2)) = 1 := by norm_num
      rw [harg, Real.lt_log_iff_exp_lt (by linarith)]
      have harg2 : (1 / 2 : ℝ) = ((1 : ℕ) / (2 : ℕ) : ℝ) := by norm_num
      rw [harg2]; linarith
    have hrec15 : recDrive P (3 / 2) = 35919 / 15740 := by
      simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
    simp only [I0Eq, P, cortes2013Params] at hrec15 ⊢
    rw [hrec15]
    linarith
  have hI0_45 : I0Eq P (9 / 2) < -44 / 25 := by linarith [hcert.2.1.2.1]
  have hI0_6 : -44 / 25 < I0Eq P 6 := by
    have h4_lo : (54 : ℝ) < (Real.exp 1) ^ 4 := by
      have hlt := pow_lt_pow_left₀ he1 (by norm_num) (show 4 ≠ 0 by norm_num)
      have hnum : (54 : ℝ) < (271828 / 100000 : ℝ) ^ 4 := by norm_num
      linarith
    have hexp4 : (54 : ℝ) < Real.exp 4 := by
      have h := (exp_rat_bounds_pos (p := 4) (q := 1) (lo := 54) (hi := 55)
        (by norm_num) (by norm_num) (by simpa using h4_lo)
        (by
          have hlt := pow_lt_pow_left₀ he2 (le_of_lt (Real.exp_pos 1)) (show 4 ≠ 0 by norm_num)
          have hnum : (271829 / 100000 : ℝ) ^ 4 < 55 := by norm_num
          simpa using lt_trans hlt hnum)).1
      simpa using h
    have ht_hi : Real.exp (-6 / (3 / 2 : ℝ)) < 1 / 54 := by
      have harg : (-6 / (3 / 2 : ℝ)) = -4 := by norm_num
      rw [harg, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp4
    have hlog_b := log_one_sub_bounds (t := Real.exp (-6 / (3 / 2 : ℝ)))
      (le_of_lt (Real.exp_pos _)) (by linarith)
    have hI0_rew : I0Eq P 6 = 6 + (3 / 2 : ℝ) * Real.log (1 - Real.exp (-6 / (3 / 2))) - recDrive P 6 := by
      simp only [I0Eq, P, cortes2013Params]
      rw [log_exp_sub_one_eq (by norm_num) (by norm_num)]
    have hrec6 : recDrive P 6 = 2763 / 365 := by
      simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
    rw [hI0_rew, hrec6]
    have hdiv_ub := div_sq_le_of_le (t := Real.exp (-6 / (3 / 2 : ℝ))) (hi := 1 / 54)
      (le_of_lt (Real.exp_pos _)) (le_of_lt ht_hi) (by norm_num)
    linarith [hlog_b.1, hdiv_ub]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Three distinct coexisting equilibria at I0 = -44/25 by IVT
    have h1_mem : (-44 / 25 : ℝ) ∈ I0Eq P '' Set.Icc (3 / 10) (3 / 2) :=
      intermediate_value_Icc (by norm_num)
        (hcont_I0.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
        ⟨le_of_lt hI0_03, le_of_lt hI0_15⟩
    obtain ⟨E1, ⟨hE1_lo, hE1_hi⟩, hE1_eq⟩ := h1_mem
    have h2_mem : (-44 / 25 : ℝ) ∈ I0Eq P '' Set.Icc (3 / 2) (9 / 2) :=
      intermediate_value_Icc' (by norm_num)
        (hcont_I0.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
        ⟨le_of_lt hI0_45, le_of_lt hI0_15⟩
    obtain ⟨E2, ⟨hE2_lo, hE2_hi⟩, hE2_eq⟩ := h2_mem
    have h3_mem : (-44 / 25 : ℝ) ∈ I0Eq P '' Set.Icc (9 / 2) 6 :=
      intermediate_value_Icc (by norm_num)
        (hcont_I0.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
        ⟨le_of_lt hI0_45, le_of_lt hI0_6⟩
    obtain ⟨E3, ⟨hE3_lo, hE3_hi⟩, hE3_eq⟩ := h3_mem
    have hE1_gt : 3 / 10 < E1 := lt_of_le_of_ne hE1_lo (fun h => by rw [← h] at hE1_eq; linarith)
    have hE1_lt : E1 < 3 / 2 := lt_of_le_of_ne hE1_hi (fun h => by rw [h] at hE1_eq; linarith)
    have hE2_gt : 3 / 2 < E2 := lt_of_le_of_ne hE2_lo (fun h => by rw [← h] at hE2_eq; linarith)
    have hE2_lt : E2 < 9 / 2 := lt_of_le_of_ne hE2_hi (fun h => by rw [h] at hE2_eq; linarith)
    have hE3_gt : 9 / 2 < E3 := lt_of_le_of_ne hE3_lo (fun h => by rw [← h] at hE3_eq; linarith)
    have hE3_lt : E3 < 6 := lt_of_le_of_ne hE3_hi (fun h => by rw [h] at hE3_eq; linarith)
    exact ⟨E1, E2, E3, hE1_gt, hE1_lt, hE2_gt, hE2_lt, hE3_gt, hE3_lt,
      (hred.1 _ _ _ _).mpr ⟨by linarith, rfl, rfl, hE1_eq.symm⟩,
      (hred.1 _ _ _ _).mpr ⟨by linarith, rfl, rfl, hE2_eq.symm⟩,
      (hred.1 _ _ _ _).mpr ⟨by linarith, rfl, rfl, hE3_eq.symm⟩⟩
  · -- 2a. Saddle-node SN1 in (3/4, 3/2)
    have hd_34 : 0 < dI0Eq P (3 / 4) := by
      have hexp_12 : Real.exp ((1 : ℕ) / (2 : ℕ)) < (165 / 100 : ℝ) :=
        (exp_rat_bounds_pos (p := 1) (q := 2) (lo := 1) (hi := 165 / 100)
          (by norm_num) (by norm_num)
          (by simp only [one_pow, pow_one]; linarith)
          (by simp only [pow_one]; norm_num at he2 ⊢; linarith)).2
      have hgp_lt : eqGainDeriv P (3 / 4) < 13 / 33 := by
        simp only [eqGainDeriv, P, cortes2013Params]
        have harg : (-(3 / 4 : ℝ) / (3 / 2)) = -((1 : ℕ) / (2 : ℕ) : ℝ) := by norm_num
        rw [harg, Real.exp_neg, ← one_div]
        have := one_div_lt_one_div_of_lt (Real.exp_pos _) hexp_12
        linarith
      have hgp_pos : 0 < eqGainDeriv P (3 / 4) := by
        simp only [eqGainDeriv, P, cortes2013Params]
        have : Real.exp (-(3 / 4 : ℝ) / (3 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      have hinv : (33 / 13 : ℝ) < 1 / eqGainDeriv P (3 / 4) := by
        have := one_div_lt_one_div_of_lt hgp_pos hgp_lt
        linarith
      have hdR : dRecDrive P (3 / 4) < 2 := by
        simp only [dRecDrive, uEq, P, cortes2013Params]; norm_num
      simp only [dI0Eq]; linarith
    have hd_32 : dI0Eq P (3 / 2) < 0 := by
      have hneg := exp_neg_from_pos (by norm_num) he1 he2
      have hgp_gt : (632 / 1000 : ℝ) < eqGainDeriv P (3 / 2) := by
        simp only [eqGainDeriv, P, cortes2013Params]
        have harg : (-(3 / 2 : ℝ) / (3 / 2)) = -1 := by norm_num
        rw [harg]; linarith [hneg.2]
      have hinv : 1 / eqGainDeriv P (3 / 2) < 1000 / 632 := by
        have := one_div_lt_one_div_of_lt (by norm_num) hgp_gt
        linarith
      have hdR : (165 / 100 : ℝ) < dRecDrive P (3 / 2) := by
        simp only [dRecDrive, uEq, P, cortes2013Params]; norm_num
      simp only [dI0Eq]; linarith
    have hmem : (0 : ℝ) ∈ dI0Eq P '' Set.Icc (3 / 4) (3 / 2) :=
      intermediate_value_Icc' (by norm_num)
        ((continuousOn_dI0Eq P).mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
        ⟨le_of_lt hd_32, le_of_lt hd_34⟩
    obtain ⟨E_sn1, ⟨hlo, hhi⟩, hz⟩ := hmem
    have hgt : 3 / 4 < E_sn1 := lt_of_le_of_ne hlo (fun h => by rw [← h] at hz; linarith)
    have hlt : E_sn1 < 3 / 2 := lt_of_le_of_ne hhi (fun h => by rw [h] at hz; linarith)
    exact ⟨E_sn1, hgt, hlt, (solution_jacobian_determinant_fold_identity P (by linarith)).2.1.mpr hz⟩
  · -- 2b. Saddle-node SN2 in (3, 9/2)
    have hd_3 : dI0Eq P 3 < 0 := by
      have hdet_pos : 0 < (tmJacEq P 3).det := by
        have hc0_neg : charC0 (tmJacEq P 3) < 0 := hcert.1.2.2.1.2.1
        simp only [charC0] at hc0_neg; linarith
      exact (solution_jacobian_determinant_fold_identity P (by norm_num)).2.2.1.mp hdet_pos
    have hd_45 : 0 < dI0Eq P (9 / 2) := by
      have hdet_neg : (tmJacEq P (9 / 2)).det < 0 := by
        have hc0_pos : 0 < charC0 (tmJacEq P (9 / 2)) := hcert.2.1.2.2.2.1
        simp only [charC0] at hc0_pos; linarith
      exact (solution_jacobian_determinant_fold_identity P (by norm_num)).2.2.2.mp hdet_neg
    have hmem : (0 : ℝ) ∈ dI0Eq P '' Set.Icc 3 (9 / 2) :=
      intermediate_value_Icc (by norm_num)
        ((continuousOn_dI0Eq P).mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
        ⟨le_of_lt hd_3, le_of_lt hd_45⟩
    obtain ⟨E_sn2, ⟨hlo, hhi⟩, hz⟩ := hmem
    have hgt : 3 < E_sn2 := lt_of_le_of_ne hlo (fun h => by rw [← h] at hz; linarith)
    have hlt : E_sn2 < 9 / 2 := lt_of_le_of_ne hhi (fun h => by rw [h] at hz; linarith)
    exact ⟨E_sn2, hgt, hlt, (solution_jacobian_determinant_fold_identity P (by linarith)).2.1.mpr hz⟩
  · exact cortes2013_H2_bracket
  · exact cortes2013_H1_bracket

/-- Helper for Theorem 8: for every E >= 12 at Cortes et al. Table S1 parameters,
    dI0Eq > 0 and the 3x3 Jacobian is strictly Routh-Hurwitz stable (pure algebra, no exp approx). -/
private lemma cortes2013_stable_ge_12 :
    let P := cortes2013Params
    ∀ E, 12 ≤ E →
      0 < dI0Eq P E ∧
      isRouthHurwitz3 (charC2 (tmJacEq P E)) (charC1 (tmJacEq P E)) (charC0 (tmJacEq P E)) := by
  dsimp only
  set P := cortes2013Params
  have hred := solution_equilibrium_reduction_and_ei_balance P
  intro E hE12
  have hEpos : 0 < E := by linarith
  have hu_ge : uEq P 12 ≤ uEq P E := uEq_mono P (by norm_num) hE12
  have hu_12 : uEq P 12 = 57 / 64 := by simp only [uEq, P, cortes2013Params]; norm_num
  have hu_gt : (57 / 64 : ℝ) ≤ uEq P E := by linarith
  have hu_lt1 : uEq P E < 1 := (hred.2.1 E hEpos).2.1
  have hu_pos : 0 < uEq P E := by linarith
  have hx_pos : 0 < xEq P E := (hred.2.1 E hEpos).2.2.1
  have hgp_pos : 0 < eqGainDeriv P E := by
    simp only [eqGainDeriv]
    have : Real.exp (-E / P.alpha) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) P.halpha)
    linarith
  have hgp_lt1 : eqGainDeriv P E < 1 := by
    simp only [eqGainDeriv]; linarith [Real.exp_pos (-E / P.alpha)]
  have hdI0_pos : 0 < dI0Eq P E := by
    have hinv_gt1 : 1 < 1 / eqGainDeriv P E := (one_lt_div hgp_pos).mpr hgp_lt1
    have hdq_lt1 : 1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 < 1 := by
      have h1U : 0 < 1 - P.U := by linarith [P.hU_lt_one]
      have hU := P.hU_pos; have hF := P.htauF
      have : 0 < (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2 := by positivity
      linarith
    have hq_ge : (57 / 64 : ℝ) * 12 ≤ uEq P E * E := by nlinarith
    have hdx_ge : (1 + (1 / 5 : ℝ) * ((57 / 64) * 12)) ^ 2 ≤ (1 + P.tauD * (uEq P E * E)) ^ 2 := by
      have hD : P.tauD = 1 / 5 := rfl; rw [hD]; nlinarith
    have hdRec_lt1 : dRecDrive P E < 1 := by
      simp only [dRecDrive]
      rw [div_lt_one (by have hD := P.htauD; positivity)]
      have hJ : P.J = 307 / 100 := rfl; rw [hJ]; nlinarith
    simp only [dI0Eq]; linarith
  set u := uEq P E
  set x := xEq P E
  set gp := eqGainDeriv P E
  set a11 := (1 - gp * P.J * u * x) / P.tau
  set a12 := gp * P.J * u * E / P.tau
  set a13 := gp * P.J * x * E / P.tau
  set a21 := u * x
  set a22 := 1 / P.tauD + u * E
  set a23 := x * E
  set a31 := P.U * (1 - u)
  set a33 := 1 / P.tauF + P.U * E
  have hux_le : u * x ≤ 5 / 17 := by
    simp only [u, x, xEq]
    have hrew : uEq P E * (1 / (1 + P.tauD * uEq P E * E)) =
        uEq P E / (1 + P.tauD * uEq P E * E) := by ring
    rw [hrew, div_le_div_iff₀ (by have hD := P.htauD; positivity) (by norm_num)]
    have hD : P.tauD = 1 / 5 := rfl; rw [hD]
    nlinarith [hu_lt1, hu_pos, hE12]
  have ha11_pos : 0 < a11 := by
    simp only [a11]
    apply div_pos _ P.htau
    have hJ : P.J = 307 / 100 := rfl; rw [hJ]
    have hux_nn : 0 ≤ u * x := by positivity
    nlinarith
  have ha12_pos : 0 < a12 := by simp only [a12]; have hJ := P.hJ; have ht := P.htau; positivity
  have ha22_pos : 0 < a22 := by simp only [a22]; have hD := P.htauD; positivity
  have ha33_pos : 0 < a33 := by simp only [a33]; have hF := P.htauF; have hU := P.hU_pos; positivity
  have hu2_dom : P.U * (1 - u) < u ^ 2 := by
    have hU : P.U = 3 / 10 := rfl; rw [hU]; nlinarith [hu_gt]
  have hpair1 : a13 * a31 < a12 * a21 := by
    have hdiff : a12 * a21 - a13 * a31 = (gp * P.J * x * E / P.tau) * (u ^ 2 - P.U * (1 - u)) := by
      simp only [a12, a21, a13, a31]; ring
    have hfac_pos : 0 < gp * P.J * x * E / P.tau := by have hJ := P.hJ; have ht := P.htau; positivity
    nlinarith
  have hpair2 : a23 * a31 < a21 * a22 := by
    have hdiff : a21 * a22 - a23 * a31 = x * (u / P.tauD + (u ^ 2 - P.U * (1 - u)) * E) := by
      simp only [a21, a22, a23, a31]; ring
    have hbr_pos : 0 < u / P.tauD + (u ^ 2 - P.U * (1 - u)) * E := by
      have h1 : 0 < u / P.tauD := div_pos hu_pos P.htauD
      have h2 : 0 < (u ^ 2 - P.U * (1 - u)) * E := mul_pos (by linarith) hEpos
      linarith
    nlinarith
  have hpair3 : a13 * a31 < a22 * a33 := by
    have hxE_lt : x * E < 320 / 57 := by
      simp only [x, xEq]
      have hrew : 1 / (1 + P.tauD * uEq P E * E) * E = E / (1 + P.tauD * uEq P E * E) := by ring
      rw [hrew, div_lt_div_iff₀ (by have hD := P.htauD; positivity) (by norm_num)]
      have hD : P.tauD = 1 / 5 := rfl; rw [hD]
      nlinarith [hu_gt, hEpos]
    have h1u_le : 1 - u ≤ 7 / 64 := by linarith
    have ha13a31_lt : a13 * a31 < 44 := by
      simp only [a13, a31]
      have hJ : P.J = 307 / 100 := rfl
      have htau : P.tau = 13 / 1000 := rfl
      have hU : P.U = 3 / 10 := rfl
      rw [hJ, htau, hU]
      have h1 : gp * (307 / 100) * (x * E) < (307 / 100) * (320 / 57) := by
        have hxE_pos : 0 < x * E := by positivity
        nlinarith
      have h2 : 0 ≤ (3 / 10 : ℝ) * (1 - u) := by linarith
      have h3 : (3 / 10 : ℝ) * (1 - u) ≤ (3 / 10) * (7 / 64) := by linarith
      have h4 : 0 < gp * (307 / 100) * (x * E) := by positivity
      have hprod : gp * (307 / 100) * (x * E) * ((3 / 10) * (1 - u)) ≤
          (307 / 100) * (320 / 57) * ((3 / 10) * (7 / 64)) := by nlinarith
      have hrew : gp * (307 / 100) * x * E / (13 / 1000) * (3 / 10 * (1 - u)) =
          gp * (307 / 100) * (x * E) * ((3 / 10) * (1 - u)) / (13 / 1000) := by ring
      rw [hrew]
      linarith
    have ha22a33_gt : 60 < a22 * a33 := by
      simp only [a22, a33]
      have hD : P.tauD = 1 / 5 := rfl
      have hF : P.tauF = 3 / 2 := rfl
      have hU : P.U = 3 / 10 := rfl
      rw [hD, hF, hU]
      have h22 : 15 < 1 / (1 / 5 : ℝ) + u * E := by nlinarith [hu_gt, hE12]
      have h33 : 4 < 1 / (3 / 2 : ℝ) + (3 / 10) * E := by linarith
      nlinarith
    linarith
  have hc2_eq : charC2 (tmJacEq P E) = a11 + a22 + a33 := charC2_tmJacEq P E
  have hc1_eq : charC1 (tmJacEq P E) =
      a11 * a22 + a11 * a33 + a12 * a21 - a13 * a31 + a22 * a33 := charC1_tmJacEq P E
  have hc0_eq : charC0 (tmJacEq P E) =
      a11 * a22 * a33 + a12 * a21 * a33 + a12 * a23 * a31 - a13 * a22 * a31 := charC0_tmJacEq P E
  have hc2_pos : 0 < charC2 (tmJacEq P E) := by
    rw [hc2_eq]; exact add_pos (add_pos ha11_pos ha22_pos) ha33_pos
  have hc0_pos : 0 < charC0 (tmJacEq P E) :=
    neg_pos.mpr ((solution_jacobian_determinant_fold_identity P hEpos).2.2.2.mpr hdI0_pos)
  have hH_pos : 0 < hopfQty (charC2 (tmJacEq P E)) (charC1 (tmJacEq P E)) (charC0 (tmJacEq P E)) := by
    rw [hc2_eq, hc1_eq, hc0_eq]
    exact hopfQty_pos_of_sign_pattern ha11_pos ha12_pos ha22_pos ha33_pos hpair1 hpair2 hpair3
  exact ⟨hdI0_pos, hc2_pos, hc0_pos, hH_pos⟩

/-- Solution 8 (Formal Disproof of the Published Fig. 2 Caption Sign Erratum `I0 = +1.82`):
    In Cortes et al. (2013), Fig. 2 caption prints `I0 ≈ 1.82` (missing minus sign relative to the
    main text p. 2 value `I0 ≈ -1.82`) for the second homoclinic bifurcation `HO2`.
    We formally prove that for `cortes2013Params` and EVERY `I0 >= 182/100`:
    1. Every equilibrium `(E, x, u)` satisfies `12 < E`;
    2. For every `E >= 12`, `0 < dI0Eq P E` (strictly monotone equilibrium curve), so at most one
       equilibrium exists, AND at `I0 = +1.82` a unique equilibrium exists in `(12, 27/2)`;
    3. For every `E >= 12`, the 3x3 Jacobian `tmJacEq P E` is STRICTLY ROUTH-HURWITZ STABLE
       (`isRouthHurwitz3`, all eigenvalues have strictly negative real part, 0D unstable manifold).
    Hence no saddle equilibrium — and no homoclinic bifurcation to an equilibrium — exists at
    `I0 = +1.82`. -/
theorem solution_erratum_positive_I0_182_unique_stable :
    let P := cortes2013Params
    (∀ I0 E x u, 182 / 100 ≤ I0 → isEquilibrium P I0 E x u → 12 < E) ∧
    (∀ E, 12 ≤ E →
      0 < dI0Eq P E ∧
      isRouthHurwitz3 (charC2 (tmJacEq P E)) (charC1 (tmJacEq P E)) (charC0 (tmJacEq P E))) ∧
    (∃! E, isEquilibrium P (182 / 100) E (xEq P E) (uEq P E)) := by
  dsimp only
  set P := cortes2013Params
  have hred := solution_equilibrium_reduction_and_ei_balance P
  -- Helper: I0Eq P E < E - recDrive P E for all E > 0
  have hI0_lt_sub : ∀ E, 0 < E → I0Eq P E < E - recDrive P E := by
    intro E hE
    simp only [I0Eq]
    have hlog : P.alpha * Real.log (Real.exp (E / P.alpha) - 1) < E := by
      rw [log_exp_sub_one_eq P.halpha hE]
      have h1m_pos : 0 < 1 - Real.exp (-E / P.alpha) := by
        have : Real.exp (-E / P.alpha) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) P.halpha)
        linarith
      have h1m_lt1 : 1 - Real.exp (-E / P.alpha) < 1 := by linarith [Real.exp_pos (-E / P.alpha)]
      have hlog_neg : Real.log (1 - Real.exp (-E / P.alpha)) < 0 := Real.log_neg h1m_pos h1m_lt1
      nlinarith [P.halpha]
    linarith
  -- Part 1: For all E in (0, 12], I0Eq P E < 182/100 (7 pure-rational breakpoint intervals!)
  have hI0_lt_182_le12 : ∀ E, 0 < E → E ≤ 12 → I0Eq P E < 182 / 100 := by
    intro E hE hE12
    have hsub := hI0_lt_sub E hE
    by_cases h1 : E ≤ 3 / 2
    · have : 0 < recDrive P E := (hred.2.1 E hE).2.2.2.2.1
      linarith
    · push Not at h1
      by_cases h2 : E ≤ 3
      · have hm := recDrive_mono P (by norm_num) (le_of_lt h1)
        have hv : (22 / 10 : ℝ) < recDrive P (3 / 2) := by
          simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
        linarith
      · push Not at h2
        by_cases h3 : E ≤ 6
        · have hm := recDrive_mono P (by norm_num) (le_of_lt h2)
          have hv : (45 / 10 : ℝ) < recDrive P 3 := by
            simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
          linarith
        · push Not at h3
          by_cases h4 : E ≤ 9
          · have hm := recDrive_mono P (by norm_num) (le_of_lt h3)
            have hv : (75 / 10 : ℝ) < recDrive P 6 := by
              simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
            linarith
          · push Not at h4
            by_cases h5 : E ≤ 21 / 2
            · have hm := recDrive_mono P (by norm_num) (le_of_lt h4)
              have hv : (93 / 10 : ℝ) < recDrive P 9 := by
                simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
              linarith
            · push Not at h5
              by_cases h6 : E ≤ 47 / 4
              · have hm := recDrive_mono P (by norm_num) (le_of_lt h5)
                have hv : (995 / 100 : ℝ) < recDrive P (21 / 2) := by
                  simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
                linarith
              · push Not at h6
                have hm := recDrive_mono P (by norm_num) (le_of_lt h6)
                have hv : (103 / 10 : ℝ) < recDrive P (47 / 4) := by
                  simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
                linarith
  have hgt12 : ∀ I0 E x u, 182 / 100 ≤ I0 → isEquilibrium P I0 E x u → 12 < E := by
    intro I0 E x u hI0 heq
    obtain ⟨hEpos, _, _, hI0_eq⟩ := (hred.1 I0 E x u).mp heq
    by_contra hle
    push Not at hle
    have := hI0_lt_182_le12 E hEpos hle
    linarith
  have hstab12 := cortes2013_stable_ge_12
  refine ⟨hgt12, hstab12, ?_⟩
  -- Part 3: Unique existence of equilibrium at I0 = +182/100 (in (12, 27/2))
  have hI0_12 : I0Eq P 12 < 182 / 100 := hI0_lt_182_le12 12 (by norm_num) le_rfl
  have hI0_27_2 : 182 / 100 < I0Eq P (27 / 2) := by
    -- E = 27/2 => E/alpha = 9, exp(-9) < 1/1000, recDrive(27/2) = 10.8785... => I0Eq(27/2) > 2.6 > 1.82!
    obtain ⟨he1, _⟩ := exp_one_bounds
    have h9_lo : (1000 : ℝ) < (Real.exp 1) ^ 9 := by
      have hlt := pow_lt_pow_left₀ he1 (by norm_num) (show 9 ≠ 0 by norm_num)
      have hnum : (1000 : ℝ) < (271828 / 100000 : ℝ) ^ 9 := by norm_num
      linarith
    have hexp9 : (1000 : ℝ) < Real.exp 9 := by
      have hpow : Real.exp 9 = (Real.exp 1) ^ 9 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have ht_hi : Real.exp (-(27 / 2) / (3 / 2 : ℝ)) < 1 / 1000 := by
      have harg : (-(27 / 2) / (3 / 2 : ℝ)) = -9 := by norm_num
      rw [harg, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp9
    have hlog_b := log_one_sub_bounds (t := Real.exp (-(27 / 2) / (3 / 2 : ℝ)))
      (le_of_lt (Real.exp_pos _)) (by linarith)
    have hI0_rew : I0Eq P (27 / 2) =
        27 / 2 + (3 / 2 : ℝ) * Real.log (1 - Real.exp (-(27 / 2) / (3 / 2))) - recDrive P (27 / 2) := by
      simp only [I0Eq, P, cortes2013Params]
      rw [log_exp_sub_one_eq (by norm_num) (by norm_num)]
    have hrec_lt : recDrive P (27 / 2) < 11 := by
      simp only [recDrive, uEq, xEq, P, cortes2013Params]; norm_num
    rw [hI0_rew]
    have hdiv_ub := div_sq_le_of_le (t := Real.exp (-(27 / 2) / (3 / 2 : ℝ))) (hi := 1 / 1000)
      (le_of_lt (Real.exp_pos _)) (le_of_lt ht_hi) (by norm_num)
    linarith [hlog_b.1, hdiv_ub]
  have hcont_I0 : ContinuousOn (I0Eq P) (Set.Icc 12 (27 / 2)) := fun e he =>
    (hred.2.2.2.1 e (by linarith [he.1])).2.1.continuousAt.continuousWithinAt
  obtain ⟨E0, ⟨hE0_lo, _⟩, hE0_eq⟩ :=
    intermediate_value_Icc (by norm_num) hcont_I0 ⟨le_of_lt hI0_12, le_of_lt hI0_27_2⟩
  refine ⟨E0, (hred.1 _ _ _ _).mpr ⟨by linarith, rfl, rfl, hE0_eq.symm⟩, ?_⟩
  intro E1 hE1_eq_p
  have hE0_gt12 : 12 < E0 := hgt12 _ _ _ _ le_rfl ((hred.1 _ _ _ _).mpr ⟨by linarith, rfl, rfl, hE0_eq.symm⟩)
  have hE1_gt12 : 12 < E1 := hgt12 _ _ _ _ le_rfl hE1_eq_p
  have hE1_I0 : I0Eq P E1 = 182 / 100 := ((hred.1 _ _ _ _).mp hE1_eq_p).2.2.2.symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (I0Eq P) hlt
      (fun e he => (hred.2.2.2.1 e (by linarith [he.1])).2.1.continuousAt.continuousWithinAt)
      (fun e he => (hred.2.2.2.1 e (by linarith [he.1])).2.1.differentiableAt.differentiableWithinAt)
    rw [(hred.2.2.2.1 c (by linarith [hc_mem.1])).2.1.deriv] at hc
    have hz : (I0Eq P E0 - I0Eq P E1) / (E0 - E1) = 0 := by rw [hE0_eq, hE1_I0, sub_self, zero_div]
    linarith [(hstab12 c (by linarith [hc_mem.1])).1]
  · obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (I0Eq P) hgt
      (fun e he => (hred.2.2.2.1 e (by linarith [he.1])).2.1.continuousAt.continuousWithinAt)
      (fun e he => (hred.2.2.2.1 e (by linarith [he.1])).2.1.differentiableAt.differentiableWithinAt)
    rw [(hred.2.2.2.1 c (by linarith [hc_mem.1])).2.1.deriv] at hc
    have hz : (I0Eq P E1 - I0Eq P E0) / (E1 - E0) = 0 := by rw [hE0_eq, hE1_I0, sub_self, zero_div]
    linarith [(hstab12 c (by linarith [hc_mem.1])).1]

end BioProblems.TsodyksMarkramSTPBifurcation
