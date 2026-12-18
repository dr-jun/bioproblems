import BioProblems.Statements.ConformableFHNNeuronSync
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for the Fractional Conformable FitzHugh-Nagumo Neuron System

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 analytical theorem suites and 4
verbatim-verified published-paper errata auditing:

I. E. Sacu (2024),
*Dynamics and synchronization control of fractional conformable neuron system*,
*Cognitive Neurodynamics*, 18:1833-1848, PMC11333422, PMID:39170599,
DOI:10.1007/s11571-023-09933-3:

1. `solution_conformable_calculus_and_ftc_erratum`
2. `solution_time_reparameterization_and_piecewise_adm_speed_paradox`
3. `solution_fhn_equilibria_hopf_threshold_and_subcriticality`
4. `solution_adomian_polynomials_and_fhn_recurrence`
5. `solution_uncontrolled_coupling_global_sync_and_sd_erratum`
6. `solution_lyapunov_controller_audit_and_strict_completion`
7. `solution_global_dissipativity_absorbing_set_and_fractional_sync_rate`
-/

namespace BioProblems.ConformableFHNNeuronSync

noncomputable section

/-! ### Helper Lemmas: Complex Quadratics, Conformable Clocks, `rpow` Subadditivity & Gronwall -/

/-- Every complex root of `z^2 + b z + c = 0` with `b > 0, c > 0` has `Re(z) < 0`. -/
private lemma complex_quadratic_hurwitz {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {z : ℂ}
    (hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : z.re < 0 := by
  have hre : z.re ^ 2 - z.im ^ 2 + b * z.re + c = 0 := by
    have := congr_arg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, sq] at this
    linarith
  have him : z.im * (2 * z.re + b) = 0 := by
    have := congr_arg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, sq] at this
    linarith
  rcases mul_eq_zero.mp him with hy | h2x
  · rw [hy] at hre
    by_contra hge
    push Not at hge
    have hsq : 0 ≤ z.re ^ 2 := sq_nonneg z.re
    have hbx : 0 ≤ b * z.re := mul_nonneg hb.le hge
    linarith
  · linarith

/-- Every complex root of `z^2 + b z + c = 0` with `b < 0, c > 0` has `Re(z) > 0`. -/
private lemma complex_quadratic_unstable {b c : ℝ} (hb : b < 0) (hc : 0 < c) {z : ℂ}
    (hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : 0 < z.re := by
  have hneg : (-z) ^ 2 + ((-b : ℝ) : ℂ) * (-z) + (c : ℂ) = 0 := by
    push_cast
    linear_combination hz
  have hre := complex_quadratic_hurwitz (b := -b) (c := c) (by linarith) hc hneg
  simp only [Complex.neg_re] at hre
  linarith

/-- Characteristic determinant of a `2x2` matrix `!![a, b; c, d]` over `C`. -/
private lemma char_det_fin2 (z a b c d : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![a, b; c, d]) =
      z ^ 2 + (-(a + d)) * z + (a * d - b * c) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, ↓reduceIte, mul_one,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_zero]
  ring

/-- Derivative of the zero-anchored conformal clock `s(t) = t^alpha / alpha` for `t > 0`. -/
private lemma hasDerivAt_confClock {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    HasDerivAt (confClock α) (t ^ (α - 1)) t := by
  unfold confClock
  have h1 : HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  exact (h1.div_const α).congr_deriv (mul_div_cancel_left₀ _ hα)

/-- Derivative of the `t0`-shifted conformal clock `s_{t0}(t) = (t - t0)^alpha / alpha` for `t > t0`. -/
private lemma hasDerivAt_confClockShifted {t0 α t : ℝ} (hα : α ≠ 0) (ht : t0 < t) :
    HasDerivAt (confClockShifted t0 α) ((t - t0) ^ (α - 1)) t := by
  unfold confClockShifted
  have hsub : HasDerivAt (fun x : ℝ => x - t0) 1 t := (hasDerivAt_id t).sub_const t0
  have hpos : t - t0 ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hrp : HasDerivAt (fun x : ℝ => (x - t0) ^ α) (1 * α * (t - t0) ^ (α - 1)) t :=
    hsub.rpow_const (Or.inl hpos)
  exact (hrp.div_const α).congr_deriv (by rw [one_mul, mul_div_cancel_left₀ _ hα])

/-- Strict subadditivity of `u -> u^alpha` for `0 < alpha < 1` and `u, v > 0`. -/
private lemma rpow_subadditive_strict {α u v : ℝ} (hα1 : α < 1) (hu : 0 < u) (hv : 0 < v) :
    (u + v) ^ α < u ^ α + v ^ α := by
  have huv : 0 < u + v := add_pos hu hv
  have h1 : u / (u + v) < (u / (u + v)) ^ α := by
    have hlt1 : u / (u + v) < 1 := (div_lt_one huv).mpr (by linarith)
    have hpos : 0 < u / (u + v) := div_pos hu huv
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 hα1
  have h2 : v / (u + v) < (v / (u + v)) ^ α := by
    have hlt1 : v / (u + v) < 1 := (div_lt_one huv).mpr (by linarith)
    have hpos : 0 < v / (u + v) := div_pos hv huv
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 hα1
  have hsum : 1 < (u / (u + v)) ^ α + (v / (u + v)) ^ α := by
    have h1eq : u / (u + v) + v / (u + v) = 1 := by field_simp [huv.ne']
    linarith
  rw [Real.div_rpow hu.le huv.le, Real.div_rpow hv.le huv.le, ← add_div] at hsum
  have hpow : 0 < (u + v) ^ α := Real.rpow_pos_of_pos huv α
  rwa [one_lt_div hpow] at hsum

/-- Zero-anchored conformable Gronwall decay inequality: if `V` is continuous on `[t0, t1]`
    (`0 < t0 <= t1`) and satisfies `t^(1 - alpha) V'(t) <= -lam * V(t) + R` on `(t0, t1)`, then
    `exp(lam * s(t1)) * (V(t1) - R/lam) <= exp(lam * s(t0)) * (V(t0) - R/lam)`. -/
private lemma conf_gronwall_zero_affine {α lam R t0 t1 : ℝ} {V V' : ℝ → ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (ht0 : 0 < t0) (ht : t0 ≤ t1)
    (hcont : ContinuousOn V (Set.Icc t0 t1))
    (hderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt V (V' t) t)
    (hineq : ∀ t ∈ Set.Ioo t0 t1, t ^ (1 - α) * V' t ≤ -lam * V t + R) :
    V t1 ≤ R / lam + (V t0 - R / lam) * Real.exp (-lam * (confClock α t1 - confClock α t0)) := by
  let H : ℝ → ℝ := fun t => Real.exp (lam * confClock α t) * (V t - R / lam)
  have hH_cont : ContinuousOn H (Set.Icc t0 t1) := by
    refine ContinuousOn.mul ?_ (hcont.sub continuousOn_const)
    refine Real.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.mul ?_
    unfold confClock
    refine ContinuousOn.div_const ?_ α
    intro t ht_mem
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht_mem.1
    exact (Real.continuousAt_rpow_const t α (Or.inl ht_pos.ne')).continuousWithinAt
  have hH_deriv : ∀ t ∈ Set.Ioo t0 t1,
      HasDerivAt H (Real.exp (lam * confClock α t) *
        (V' t + lam * t ^ (α - 1) * (V t - R / lam))) t := by
    intro t ht_mem
    have ht_pos : 0 < t := lt_trans ht0 ht_mem.1
    have hclk := hasDerivAt_confClock hα.ne' ht_pos
    have hexp : HasDerivAt (fun x => Real.exp (lam * confClock α x))
        (Real.exp (lam * confClock α t) * (lam * t ^ (α - 1))) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hclk.const_mul lam).exp
    have hV : HasDerivAt (fun x => V x - R / lam) (V' t) t := (hderiv t ht_mem).sub_const (R / lam)
    have hmul : HasDerivAt H (Real.exp (lam * confClock α t) * (lam * t ^ (α - 1)) * (V t - R / lam) +
        Real.exp (lam * confClock α t) * V' t) t := hexp.mul hV
    convert hmul using 1
    ring
  have hH_anti : AntitoneOn H (Set.Icc t0 t1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t0 t1) hH_cont ?_ ?_
    · intro t ht_mem
      rw [interior_Icc] at ht_mem
      exact (hH_deriv t ht_mem).differentiableAt.differentiableWithinAt
    · intro t ht_mem
      rw [interior_Icc] at ht_mem
      rw [(hH_deriv t ht_mem).deriv]
      have ht_pos : 0 < t := lt_trans ht0 ht_mem.1
      have htp : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht_pos _
      have hmul : t ^ (α - 1) * (t ^ (1 - α) * V' t) ≤ t ^ (α - 1) * (-lam * V t + R) :=
        mul_le_mul_of_nonneg_left (hineq t ht_mem) htp.le
      have hcancel : t ^ (α - 1) * t ^ (1 - α) = 1 := by
        rw [← Real.rpow_add ht_pos]
        norm_num
      have hlin : V' t + lam * t ^ (α - 1) * (V t - R / lam) ≤ 0 := by
        have h1 : V' t ≤ t ^ (α - 1) * (-lam * V t + R) := by
          calc V' t = (t ^ (α - 1) * t ^ (1 - α)) * V' t := by rw [hcancel, one_mul]
            _ = t ^ (α - 1) * (t ^ (1 - α) * V' t) := by ring
            _ ≤ t ^ (α - 1) * (-lam * V t + R) := hmul
        have h2 : t ^ (α - 1) * (-lam * V t + R) = -(lam * t ^ (α - 1) * (V t - R / lam)) := by
          field_simp [hlam.ne']
          ring
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hlin
  have hle : H t1 ≤ H t0 := hH_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  change Real.exp (lam * confClock α t1) * (V t1 - R / lam) ≤
    Real.exp (lam * confClock α t0) * (V t0 - R / lam) at hle
  have hexp_pos : 0 < Real.exp (lam * confClock α t1) := Real.exp_pos _
  have hdiv : V t1 - R / lam ≤
      (V t0 - R / lam) * Real.exp (-lam * (confClock α t1 - confClock α t0)) := by
    have hprod : Real.exp (lam * confClock α t0) / Real.exp (lam * confClock α t1) =
        Real.exp (-lam * (confClock α t1 - confClock α t0)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hprod]
    have h3 : (V t1 - R / lam) * Real.exp (lam * confClock α t1) ≤
        (V t0 - R / lam) * Real.exp (lam * confClock α t0) := by linarith
    calc V t1 - R / lam
        = (V t1 - R / lam) * Real.exp (lam * confClock α t1) / Real.exp (lam * confClock α t1) := by
            field_simp [hexp_pos.ne']
      _ ≤ (V t0 - R / lam) * Real.exp (lam * confClock α t0) / Real.exp (lam * confClock α t1) :=
            div_le_div_of_nonneg_right h3 hexp_pos.le
      _ = (V t0 - R / lam) * (Real.exp (lam * confClock α t0) / Real.exp (lam * confClock α t1)) := by
            ring
  linarith

/-- Homogeneous zero-anchored conformable Gronwall inequality (`R = 0`). -/
private lemma conf_gronwall_zero {α lam t0 t1 : ℝ} {V V' : ℝ → ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (ht0 : 0 < t0) (ht : t0 ≤ t1)
    (hcont : ContinuousOn V (Set.Icc t0 t1))
    (hderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt V (V' t) t)
    (hineq : ∀ t ∈ Set.Ioo t0 t1, t ^ (1 - α) * V' t ≤ -lam * V t) :
    V t1 ≤ V t0 * Real.exp (-lam * (confClock α t1 - confClock α t0)) := by
  have h := conf_gronwall_zero_affine (R := 0) hα hlam ht0 ht hcont hderiv (by
    intro t ht_mem
    simpa using hineq t ht_mem)
  simpa using h

/-- Homogeneous `t0`-shifted conformable Gronwall inequality (matching Eq. 2's anchor `t0`). -/
private lemma conf_gronwall_shifted {α lam t0 t1 : ℝ} {V V' : ℝ → ℝ}
    (hα : 0 < α) (_hlam : 0 < lam) (ht : t0 ≤ t1)
    (hcont : ContinuousOn V (Set.Icc t0 t1))
    (hderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt V (V' t) t)
    (hineq : ∀ t ∈ Set.Ioo t0 t1, (t - t0) ^ (1 - α) * V' t ≤ -lam * V t) :
    V t1 ≤ V t0 * Real.exp (-lam * confClockShifted t0 α t1) := by
  let H : ℝ → ℝ := fun t => Real.exp (lam * confClockShifted t0 α t) * V t
  have hH_cont : ContinuousOn H (Set.Icc t0 t1) := by
    refine ContinuousOn.mul ?_ hcont
    refine Real.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.mul ?_
    unfold confClockShifted
    refine ContinuousOn.div_const ?_ α
    exact (Real.continuous_rpow_const hα.le).comp_continuousOn (continuousOn_id.sub continuousOn_const)
  have hH_deriv : ∀ t ∈ Set.Ioo t0 t1,
      HasDerivAt H (Real.exp (lam * confClockShifted t0 α t) *
        (V' t + lam * (t - t0) ^ (α - 1) * V t)) t := by
    intro t ht_mem
    have hclk := hasDerivAt_confClockShifted (t0 := t0) hα.ne' ht_mem.1
    have hexp : HasDerivAt (fun x => Real.exp (lam * confClockShifted t0 α x))
        (Real.exp (lam * confClockShifted t0 α t) * (lam * (t - t0) ^ (α - 1))) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hclk.const_mul lam).exp
    have hmul : HasDerivAt H (Real.exp (lam * confClockShifted t0 α t) * (lam * (t - t0) ^ (α - 1)) * V t +
        Real.exp (lam * confClockShifted t0 α t) * V' t) t := hexp.mul (hderiv t ht_mem)
    convert hmul using 1
    ring
  have hH_anti : AntitoneOn H (Set.Icc t0 t1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t0 t1) hH_cont ?_ ?_
    · intro t ht_mem
      rw [interior_Icc] at ht_mem
      exact (hH_deriv t ht_mem).differentiableAt.differentiableWithinAt
    · intro t ht_mem
      rw [interior_Icc] at ht_mem
      rw [(hH_deriv t ht_mem).deriv]
      have hpos : 0 < t - t0 := sub_pos.mpr ht_mem.1
      have htp : 0 < (t - t0) ^ (α - 1) := Real.rpow_pos_of_pos hpos _
      have hmul : (t - t0) ^ (α - 1) * ((t - t0) ^ (1 - α) * V' t) ≤
          (t - t0) ^ (α - 1) * (-lam * V t) :=
        mul_le_mul_of_nonneg_left (hineq t ht_mem) htp.le
      have hcancel : (t - t0) ^ (α - 1) * (t - t0) ^ (1 - α) = 1 := by
        rw [← Real.rpow_add hpos]
        norm_num
      have hlin : V' t + lam * (t - t0) ^ (α - 1) * V t ≤ 0 := by
        have h1 : V' t ≤ (t - t0) ^ (α - 1) * (-lam * V t) := by
          calc V' t = ((t - t0) ^ (α - 1) * (t - t0) ^ (1 - α)) * V' t := by rw [hcancel, one_mul]
            _ = (t - t0) ^ (α - 1) * ((t - t0) ^ (1 - α) * V' t) := by ring
            _ ≤ (t - t0) ^ (α - 1) * (-lam * V t) := hmul
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hlin
  have hle : H t1 ≤ H t0 := hH_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hclk0 : confClockShifted t0 α t0 = 0 := by
    unfold confClockShifted
    rw [sub_self, Real.zero_rpow hα.ne', zero_div]
  change Real.exp (lam * confClockShifted t0 α t1) * V t1 ≤
    Real.exp (lam * confClockShifted t0 α t0) * V t0 at hle
  rw [hclk0, mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_pos : 0 < Real.exp (lam * confClockShifted t0 α t1) := Real.exp_pos _
  calc V t1 = (Real.exp (lam * confClockShifted t0 α t1) * V t1) *
          Real.exp (-lam * confClockShifted t0 α t1) := by
          rw [mul_comm, ← mul_assoc, ← Real.exp_add]
          have : -lam * confClockShifted t0 α t1 + lam * confClockShifted t0 α t1 = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    _ ≤ V t0 * Real.exp (-lam * confClockShifted t0 α t1) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-! ### Theorem 1: Conformable Fractional Calculus & Eqs. (1)-(3) FTC Anchor-Mismatch Erratum -/

/-- **Theorem 1 (Conformable Calculus Operational Laws, Eq. 5 Iteration & Erratum 1 FTC Refutation)**:
    1. Exact Eq. (1) limit definition coincides with `t^(1-alpha) g'(t)` for every differentiable `g`
       at `t > 0`, and satisfies the power rule, linearity, Leibniz product rule, and quotient rule.
    2. Exact Eq. (5) iterated-integral formula `C0 (t - t0)^(n alpha) / (n! alpha^n)` satisfies the
       `t0`-shifted conformable derivative recursion for every `n : N`.
    3. **Erratum 1 (Eqs. 1-3 FTC Mismatch)**: Pairing Eq. (1)'s zero-anchored derivative `T_t^alpha`
       with Eq. (2)'s `t0`-shifted integral `I_{t0}^alpha` strictly violates Eq. (3) for every
       `0 < alpha < 1` and `0 < t0 < t`: on `g(x) = x^alpha / alpha`, `T_t^alpha g = 1` identically,
       yet Eq. (2) yields `(t - t0)^alpha / alpha > (t^alpha - t0^alpha) / alpha = g(t) - g(t0)`.
    4. Exact matched-anchor repair: the `t0`-shifted pair `(T_{t0}^alpha, I_{t0}^alpha)` satisfies
       `T_{t0}^alpha ((x - t0)^alpha / alpha) = 1` and restores FTC identically. -/
theorem solution_conformable_calculus_and_ftc_erratum :
    (∀ (α t g' : ℝ) (g : ℝ → ℝ), 0 < t → HasDerivAt g g' t →
      Filter.Tendsto (fun ε : ℝ => (g (t + ε * t ^ (1 - α)) - g t) / ε)
        (nhdsWithin 0 ({0}ᶜ)) (nhds (t ^ (1 - α) * g')) ∧
      confDeriv α g t = t ^ (1 - α) * g') ∧
    (∀ (α ρ t : ℝ), 0 < t → confDeriv α (fun x => x ^ ρ) t = ρ * t ^ (ρ - α)) ∧
    (∀ (α c1 c2 t f' g' : ℝ) (f g : ℝ → ℝ), HasDerivAt f f' t → HasDerivAt g g' t →
      confDeriv α (fun x => c1 * f x + c2 * g x) t =
        c1 * confDeriv α f t + c2 * confDeriv α g t ∧
      confDeriv α (fun x => f x * g x) t =
        f t * confDeriv α g t + g t * confDeriv α f t ∧
      (g t ≠ 0 → confDeriv α (fun x => f x / g x) t =
        (g t * confDeriv α f t - f t * confDeriv α g t) / (g t) ^ 2)) ∧
    (∀ (t0 α C0 t : ℝ) (n : ℕ), 0 < α → t0 < t →
      confDerivShifted t0 α (iteratedConfConst t0 α C0 (n + 1)) t =
        iteratedConfConst t0 α C0 n t ∧
      iteratedConfConst t0 α C0 (n + 1) t0 = 0) ∧
    (∀ (α t0 t : ℝ), 0 < α → α < 1 → 0 < t0 → t0 < t →
      (∀ x : ℝ, 0 < x → confDeriv α (confClock α) x = 1) ∧
      confClock α t - confClock α t0 < iteratedConfConst t0 α 1 1 t ∧
      iteratedConfConst t0 α 1 1 t - (confClock α t - confClock α t0) =
        ((t - t0) ^ α + t0 ^ α - t ^ α) / α) ∧
    (∀ (α t0 t : ℝ), 0 < α → t0 < t →
      confDerivShifted t0 α (confClockShifted t0 α) t = 1 ∧
      confClockShifted t0 α t - confClockShifted t0 α t0 = iteratedConfConst t0 α 1 1 t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α t g' g ht hg
    have hpow : 0 < t ^ (1 - α) := Real.rpow_pos_of_pos ht (1 - α)
    have hcomp : HasDerivAt (fun ε : ℝ => g (t + ε * t ^ (1 - α))) (g' * t ^ (1 - α)) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ => t + ε * t ^ (1 - α)) (t ^ (1 - α)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (t ^ (1 - α))).const_add t
      have hg0 : HasDerivAt g g' (t + 0 * t ^ (1 - α)) := by simpa using hg
      exact hg0.comp 0 hlin
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    refine ⟨?_, ?_⟩
    · rw [mul_comm (t ^ (1 - α)) g']
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [smul_eq_mul, zero_mul, add_zero, zero_add]
      rw [div_eq_inv_mul]
    · unfold confDeriv
      rw [hg.deriv]
  · intro α ρ t ht
    unfold confDeriv
    have h1 : HasDerivAt (fun x : ℝ => x ^ ρ) (ρ * t ^ (ρ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    rw [h1.deriv]
    have hadd : t ^ (1 - α) * t ^ (ρ - 1) = t ^ (ρ - α) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    calc t ^ (1 - α) * (ρ * t ^ (ρ - 1)) = ρ * (t ^ (1 - α) * t ^ (ρ - 1)) := by ring
      _ = ρ * t ^ (ρ - α) := by rw [hadd]
  · intro α c1 c2 t f' g' f g hf hg
    refine ⟨?_, ?_, ?_⟩
    · unfold confDeriv
      have hlin : HasDerivAt (fun x => c1 * f x + c2 * g x) (c1 * f' + c2 * g') t :=
        (hf.const_mul c1).add (hg.const_mul c2)
      rw [hlin.deriv, hf.deriv, hg.deriv]
      ring
    · unfold confDeriv
      have hmul : HasDerivAt (fun x => f x * g x) (f' * g t + f t * g') t := hf.mul hg
      rw [hmul.deriv, hf.deriv, hg.deriv]
      ring
    · intro hgz
      unfold confDeriv
      have hdiv : HasDerivAt (fun x => f x / g x) ((f' * g t - f t * g') / g t ^ 2) t :=
        hf.div hg hgz
      rw [hdiv.deriv, hf.deriv, hg.deriv]
      field_simp [hgz]
  · intro t0 α C0 t n hα ht
    have hpos : 0 < t - t0 := sub_pos.mpr ht
    have hsub : HasDerivAt (fun x : ℝ => x - t0) 1 t := (hasDerivAt_id t).sub_const t0
    have hrp : HasDerivAt (fun x : ℝ => (x - t0) ^ (((n + 1 : ℕ) : ℝ) * α))
        (1 * (((n + 1 : ℕ) : ℝ) * α) * (t - t0) ^ ((((n + 1 : ℕ) : ℝ) * α) - 1)) t :=
      hsub.rpow_const (Or.inl hpos.ne')
    have hfull : HasDerivAt (iteratedConfConst t0 α C0 (n + 1))
        (C0 * (1 * (((n + 1 : ℕ) : ℝ) * α) * (t - t0) ^ ((((n + 1 : ℕ) : ℝ) * α) - 1)) /
          ((Nat.factorial (n + 1) : ℝ) * α ^ (n + 1))) t :=
      (hrp.const_mul C0).div_const _
    refine ⟨?_, ?_⟩
    · unfold confDerivShifted
      rw [hfull.deriv]
      unfold iteratedConfConst
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hpow_nat : α ^ (n + 1) = α * α ^ n := by rw [pow_succ]; ring
      have hexp : (t - t0) ^ (1 - α) * (t - t0) ^ ((((n + 1 : ℕ) : ℝ) * α) - 1) =
          (t - t0) ^ ((n : ℝ) * α) := by
        rw [← Real.rpow_add hpos]
        congr 1
        push_cast
        ring
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfacn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      have hαn : α ^ n ≠ 0 := pow_ne_zero n hα.ne'
      rw [hfac, hpow_nat]
      calc (t - t0) ^ (1 - α) *
            (C0 * (1 * (((n + 1 : ℕ) : ℝ) * α) *
              (t - t0) ^ ((((n + 1 : ℕ) : ℝ) * α) - 1)) /
              (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) * (α * α ^ n)))
          = C0 * ((t - t0) ^ (1 - α) * (t - t0) ^ ((((n + 1 : ℕ) : ℝ) * α) - 1)) /
              ((Nat.factorial n : ℝ) * α ^ n) := by
              field_simp [hn1, hfacn, hα.ne', hαn]
        _ = C0 * (t - t0) ^ ((n : ℝ) * α) / ((Nat.factorial n : ℝ) * α ^ n) := by rw [hexp]
    · unfold iteratedConfConst
      have hexp_ne : (((n + 1 : ℕ) : ℝ) * α) ≠ 0 := by positivity
      rw [sub_self, Real.zero_rpow hexp_ne, mul_zero, zero_div]
  · intro α t0 t hα hα1 ht0 ht
    have hdiff : 0 < t - t0 := sub_pos.mpr ht
    have hsub := rpow_subadditive_strict hα1 hdiff ht0
    have ht_eq : (t - t0) + t0 = t := sub_add_cancel t t0
    rw [ht_eq] at hsub
    have hiter : iteratedConfConst t0 α 1 1 t = (t - t0) ^ α / α := by
      unfold iteratedConfConst
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      unfold confDeriv
      rw [(hasDerivAt_confClock hα.ne' hx).deriv, ← Real.rpow_add hx]
      have : (1 - α) + (α - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    · rw [hiter]
      unfold confClock
      have : (t ^ α - t0 ^ α) / α < (t - t0) ^ α / α :=
        div_lt_div_of_pos_right (by linarith) hα
      rwa [sub_div] at this
    · rw [hiter]
      unfold confClock
      ring
  · intro α t0 t hα ht
    have hpos : 0 < t - t0 := sub_pos.mpr ht
    refine ⟨?_, ?_⟩
    · unfold confDerivShifted
      rw [(hasDerivAt_confClockShifted (t0 := t0) hα.ne' ht).deriv, ← Real.rpow_add hpos]
      have : (1 - α) + (α - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    · unfold confClockShifted iteratedConfConst
      rw [sub_self, Real.zero_rpow hα.ne', zero_div, sub_zero]
      simp

/-! ### Theorem 2: Exact Time-Reparameterization Equivalence & Step-Reset ADM Speed Paradox -/

/-- **Theorem 2 (Exact Time-Reparameterization Equivalence & Piecewise Step-Reset ADM Paradox)**:
    1. Any classical integer-order FHN solution `(Y1(s), Y2(s))` yields an exact conformable FHN
       solution `y_i(t) = Y_i(t^alpha / alpha)` (zero-anchored, `t > 0`) and `Y_i((t-t0)^alpha / alpha)`
       (`t0`-shifted, `t > t0`), proving exact phase-portrait and bifurcation invariance across `alpha`.
    2. Under the true zero-anchored conformable ODE (`0 < alpha < 1`), instantaneous clock speed
       `ds/dt = t^(alpha-1)` is strictly decreasing on `(0, infty)` and `< 1` for `t > 1`; moreover
       `d/dalpha (T^alpha / alpha) = T^alpha (alpha log T - 1) / alpha^2`, and at Sacu's simulation
       horizon `T = 100 s`, `s(100, 1/2) < s(100, 3/4) < s(100, 1)` (true conformable frequency
       *decreases* as `alpha` decreases over `[0, 100]`).
    3. Under piecewise step-resetting of Eq. (2)/(5) with fixed step `0 < h < 1`, the effective
       classical time-rescaling speed `Lambda(h, alpha) = h^(alpha-1) / alpha` exceeds `1`, has
       strictly negative derivative wrt `alpha` (so smaller `alpha` artificially *increases* frequency,
       explaining Fig. 2), yet diverges to `+infty` as `h -> 0+` (`Lambda(10^-3, 1/2) > 63`), proving
       mesh non-convergence to the global conformable ODE. -/
theorem solution_time_reparameterization_and_piecewise_adm_speed_paradox :
    (∀ (p : FHNParams) (α t : ℝ) (Y1 Y2 : ℝ → ℝ), 0 < α → 0 < t →
      HasDerivAt Y1 (fhnRhs1 p (Y1 (confClock α t)) (Y2 (confClock α t))) (confClock α t) →
      HasDerivAt Y2 (fhnRhs2 p (Y1 (confClock α t)) (Y2 (confClock α t))) (confClock α t) →
      confDeriv α (fun x => Y1 (confClock α x)) t =
        fhnRhs1 p (Y1 (confClock α t)) (Y2 (confClock α t)) ∧
      confDeriv α (fun x => Y2 (confClock α x)) t =
        fhnRhs2 p (Y1 (confClock α t)) (Y2 (confClock α t))) ∧
    (∀ (p : FHNParams) (t0 α t : ℝ) (Y1 Y2 : ℝ → ℝ), 0 < α → t0 < t →
      HasDerivAt Y1 (fhnRhs1 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)))
        (confClockShifted t0 α t) →
      HasDerivAt Y2 (fhnRhs2 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)))
        (confClockShifted t0 α t) →
      confDerivShifted t0 α (fun x => Y1 (confClockShifted t0 α x)) t =
        fhnRhs1 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) ∧
      confDerivShifted t0 α (fun x => Y2 (confClockShifted t0 α x)) t =
        fhnRhs2 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t))) ∧
    (∀ (α : ℝ), 0 < α → α < 1 →
      StrictAntiOn (fun t : ℝ => t ^ (α - 1)) (Set.Ioi 0) ∧
      (∀ t : ℝ, 1 < t → t ^ (α - 1) < 1)) ∧
    (∀ (T α : ℝ), 0 < T → α ≠ 0 →
      HasDerivAt (fun a : ℝ => confClock a T) (T ^ α * (α * Real.log T - 1) / α ^ 2) α) ∧
    (confClock (1 / 2) 100 < confClock (3 / 4) 100 ∧
      confClock (3 / 4) 100 < confClock 1 100) ∧
    (∀ (h α : ℝ), 0 < h → h < 1 → 0 < α →
      (α < 1 → 1 < stepResetSpeedFactor h α) ∧
      HasDerivAt (stepResetSpeedFactor h)
        (h ^ (α - 1) * (α * Real.log h - 1) / α ^ 2) α ∧
      h ^ (α - 1) * (α * Real.log h - 1) / α ^ 2 < 0) ∧
    (∀ (α M : ℝ), 0 < α → α < 1 → ∃ h : ℝ, 0 < h ∧ h < 1 ∧ M < stepResetSpeedFactor h α) ∧
    (63 < stepResetSpeedFactor (1 / 1000) (1 / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p α t Y1 Y2 hα ht hY1 hY2
    have hclk := hasDerivAt_confClock hα.ne' ht
    have hc1 : HasDerivAt (fun x => Y1 (confClock α x))
        (fhnRhs1 p (Y1 (confClock α t)) (Y2 (confClock α t)) * t ^ (α - 1)) t := hY1.comp t hclk
    have hc2 : HasDerivAt (fun x => Y2 (confClock α x))
        (fhnRhs2 p (Y1 (confClock α t)) (Y2 (confClock α t)) * t ^ (α - 1)) t := hY2.comp t hclk
    have hcancel : t ^ (1 - α) * t ^ (α - 1) = 1 := by
      rw [← Real.rpow_add ht]
      have : (1 - α) + (α - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    refine ⟨?_, ?_⟩
    · unfold confDeriv
      rw [hc1.deriv]
      calc t ^ (1 - α) * (fhnRhs1 p (Y1 (confClock α t)) (Y2 (confClock α t)) * t ^ (α - 1))
          = fhnRhs1 p (Y1 (confClock α t)) (Y2 (confClock α t)) * (t ^ (1 - α) * t ^ (α - 1)) := by
              ring
        _ = fhnRhs1 p (Y1 (confClock α t)) (Y2 (confClock α t)) := by rw [hcancel, mul_one]
    · unfold confDeriv
      rw [hc2.deriv]
      calc t ^ (1 - α) * (fhnRhs2 p (Y1 (confClock α t)) (Y2 (confClock α t)) * t ^ (α - 1))
          = fhnRhs2 p (Y1 (confClock α t)) (Y2 (confClock α t)) * (t ^ (1 - α) * t ^ (α - 1)) := by
              ring
        _ = fhnRhs2 p (Y1 (confClock α t)) (Y2 (confClock α t)) := by rw [hcancel, mul_one]
  · intro p t0 α t Y1 Y2 hα ht hY1 hY2
    have hpos : 0 < t - t0 := sub_pos.mpr ht
    have hclk := hasDerivAt_confClockShifted (t0 := t0) hα.ne' ht
    have hc1 : HasDerivAt (fun x => Y1 (confClockShifted t0 α x))
        (fhnRhs1 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) *
          (t - t0) ^ (α - 1)) t := hY1.comp t hclk
    have hc2 : HasDerivAt (fun x => Y2 (confClockShifted t0 α x))
        (fhnRhs2 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) *
          (t - t0) ^ (α - 1)) t := hY2.comp t hclk
    have hcancel : (t - t0) ^ (1 - α) * (t - t0) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hpos]
      have : (1 - α) + (α - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    refine ⟨?_, ?_⟩
    · unfold confDerivShifted
      rw [hc1.deriv]
      calc (t - t0) ^ (1 - α) *
            (fhnRhs1 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) *
              (t - t0) ^ (α - 1))
          = fhnRhs1 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) *
              ((t - t0) ^ (1 - α) * (t - t0) ^ (α - 1)) := by ring
        _ = fhnRhs1 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) := by
              rw [hcancel, mul_one]
    · unfold confDerivShifted
      rw [hc2.deriv]
      calc (t - t0) ^ (1 - α) *
            (fhnRhs2 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) *
              (t - t0) ^ (α - 1))
          = fhnRhs2 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) *
              ((t - t0) ^ (1 - α) * (t - t0) ^ (α - 1)) := by ring
        _ = fhnRhs2 p (Y1 (confClockShifted t0 α t)) (Y2 (confClockShifted t0 α t)) := by
              rw [hcancel, mul_one]
  · intro α _ hα1
    have hneg : α - 1 < 0 := by linarith
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      exact Real.rpow_lt_rpow_of_neg hx hxy hneg
    · intro t ht
      simpa [Real.one_rpow] using Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1) ht hneg
  · intro T α hT hα
    have hrp : HasDerivAt (fun a : ℝ => T ^ a) (Real.log T * 1 * T ^ α) α :=
      HasDerivAt.const_rpow hT (hasDerivAt_id α)
    have hdiv : HasDerivAt (fun a : ℝ => confClock a T)
        ((Real.log T * 1 * T ^ α * α - T ^ α * 1) / α ^ 2) α :=
      hrp.div (hasDerivAt_id α) hα
    exact hdiv.congr_deriv (by ring)
  · unfold confClock
    have h100_half : (100 : ℝ) ^ ((1 : ℝ) / 2) = 10 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    have hpow4 : ((100 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 100 ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
      norm_num
    have hpos : (0 : ℝ) < (100 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
    have h100_34_gt : (30 : ℝ) < (100 : ℝ) ^ ((3 : ℝ) / 4) := by
      by_contra h
      push Not at h
      have h4 : ((100 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (30 : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_left₀ hpos.le h 4
      rw [hpow4] at h4
      norm_num at h4
    have h100_34_lt : (100 : ℝ) ^ ((3 : ℝ) / 4) < 75 := by
      by_contra h
      push Not at h
      have h4 : (75 : ℝ) ^ (4 : ℕ) ≤ ((100 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h 4
      rw [hpow4] at h4
      norm_num at h4
    rw [h100_half, Real.rpow_one]
    constructor <;> linarith
  · intro h α hh hh1 hα
    have hlog : Real.log h < 0 := Real.log_neg hh hh1
    refine ⟨?_, ?_, ?_⟩
    · intro hα1
      unfold stepResetSpeedFactor
      have hgt1 : 1 < h ^ (α - 1) := by
        simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt hh hh1 (by linarith : α - 1 < 0)
      rw [one_lt_div hα]
      linarith
    · have hsub : HasDerivAt (fun a : ℝ => a - 1) 1 α := (hasDerivAt_id α).sub_const 1
      have hrp : HasDerivAt (fun a : ℝ => h ^ (a - 1)) (Real.log h * 1 * h ^ (α - 1)) α :=
        HasDerivAt.const_rpow hh hsub
      have hdiv : HasDerivAt (stepResetSpeedFactor h)
          ((Real.log h * 1 * h ^ (α - 1) * α - h ^ (α - 1) * 1) / α ^ 2) α :=
        hrp.div (hasDerivAt_id α) hα.ne'
      exact hdiv.congr_deriv (by ring)
    · have hpow : 0 < h ^ (α - 1) := Real.rpow_pos_of_pos hh _
      have hnum : α * Real.log h - 1 < 0 := by nlinarith
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpow hnum) (sq_pos_of_pos hα)
  · intro α M hα hα1
    let B : ℝ := max 2 (α * M + 2)
    have hB_gt1 : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hB_pos : 0 < B := by linarith
    have hexp : 0 < 1 - α := by linarith
    let h : ℝ := B ^ (-(1 / (1 - α)))
    have hh_pos : 0 < h := Real.rpow_pos_of_pos hB_pos _
    have hh_lt1 : h < 1 := by
      have hneg : -(1 / (1 - α)) < 0 := neg_lt_zero.mpr (div_pos one_pos hexp)
      dsimp only [h]
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hB_gt1 hneg
    refine ⟨h, hh_pos, hh_lt1, ?_⟩
    unfold stepResetSpeedFactor
    have hpow : h ^ (α - 1) = B := by
      dsimp only [h]
      rw [← Real.rpow_mul hB_pos.le]
      have : -(1 / (1 - α)) * (α - 1) = 1 := by field_simp [hexp.ne']; ring
      rw [this, Real.rpow_one]
    rw [hpow, lt_div_iff₀ hα]
    have hB_ge : α * M + 2 ≤ B := le_max_right _ _
    linarith
  · unfold stepResetSpeedFactor
    have hpow : ((1 : ℝ) / 1000) ^ ((1 : ℝ) / 2 - 1) = Real.sqrt 1000 := by
      have h1 : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by norm_num
      rw [h1, Real.rpow_neg (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
        Real.one_rpow, one_div, inv_inv, ← Real.sqrt_eq_rpow]
    rw [hpow]
    have hsq : (315 / 10 : ℝ) < Real.sqrt 1000 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-! ### Theorem 3: FHN Equilibrium Uniqueness, Hopf Instability Window & Subcriticality -/

/-- **Theorem 3 (FHN Equilibrium Uniqueness, Bounded Hopf Window & Subcriticality at `I_e = 0.34`)**:
    1. `(y1, y2)` is an equilibrium of Eq. (12) iff `y2 = (y1 + a)/b` and `Phi(y1) = I_e`; `Phi`
       has derivative `y1^2 + (1/b - 1) >= 1/b - 1 > 0` everywhere, is strictly increasing, and
       admits a unique real equilibrium `(y1*, y2*)` for every `I_e in R`.
    2. For all `y1 in R`, `det(J(y1)) = (1 - b) + b y1^2 >= 1 - b > 0` (no saddle-node bifurcation
       exists anywhere), while `tr(J(y1))` changes sign exclusively at `|y1| = sqrt(1 - b/c^2)`.
       Every complex eigenvalue has `Re(z) < 0` iff `I_e < I_{e,H}^-` or `I_e > I_{e,H}^+`
       (depolarization block), and `Re(z) > 0` on the bounded open window `(I_{e,H}^-, I_{e,H}^+)`.
    3. Exact Guckenheimer-Holmes first Lyapunov coefficient reduces to
       `a_GH(b, c) = c^3 (c^2 (2b - 1) - b^2) / (8 (c^2 - b^2))`, strictly positive iff
       `c^2 (2b - 1) > b^2`.
    4. At Sacu's parameters (`a = 7/10, b = 4/5, c = 3`), `0.346 < I_{e,H}^- < 0.347` and
       `1.403 < I_{e,H}^+ < 1.404`, proving that at Fig. 1g/i's firing benchmark `I_e = 0.34`,
       the unique resting equilibrium is still Hurwitz-stable (`tr(J) < 0`), while
       `a_GH(4/5, 3) = 3213/1672 > 0` certifies a subcritical Hopf bistability window. -/
theorem solution_fhn_equilibria_hopf_threshold_and_subcriticality :
    (∀ (p : FHNParams) (y1 y2 : ℝ),
      (fhnRhs1 p y1 y2 = 0 ∧ fhnRhs2 p y1 y2 = 0) ↔
        (y2 = (y1 + p.a) / p.b ∧ eqCurrentMap p.a p.b y1 = p.Ie)) ∧
    (∀ (p : FHNParams),
      (∀ y1 : ℝ, HasDerivAt (eqCurrentMap p.a p.b) (y1 ^ 2 + (1 / p.b - 1)) y1) ∧
      StrictMono (eqCurrentMap p.a p.b) ∧
      (∀ Ie : ℝ, ∃! y1 : ℝ, eqCurrentMap p.a p.b y1 = Ie)) ∧
    (∀ (p : FHNParams) (y1 : ℝ),
      Matrix.trace (fhnJacobian p y1) = fhnJacTrace p y1 ∧
      Matrix.det (fhnJacobian p y1) = fhnJacDet p y1 ∧
      1 - p.b ≤ fhnJacDet p y1 ∧
      0 < fhnJacDet p y1 ∧
      (fhnJacTrace p y1 < 0 ↔ y1Hopf p < |y1|) ∧
      (0 < fhnJacTrace p y1 ↔ |y1| < y1Hopf p)) ∧
    (∀ (p : FHNParams) (y1 : ℝ) (z : ℂ),
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (fhnJacobian p y1).map (algebraMap ℝ ℂ)) = 0 →
      (eqCurrentMap p.a p.b y1 < IeHopfLow p ∨ IeHopfHigh p < eqCurrentMap p.a p.b y1 → z.re < 0) ∧
      (IeHopfLow p < eqCurrentMap p.a p.b y1 ∧ eqCurrentMap p.a p.b y1 < IeHopfHigh p → 0 < z.re)) ∧
    (∀ (p : FHNParams) (xH : ℝ), xH ^ 2 = 1 - p.b / p.c ^ 2 →
      fhnFirstLyapunovFromDeriv p xH = fhnFirstLyapunovGH p.b p.c ∧
      (0 < fhnFirstLyapunovGH p.b p.c ↔ p.b ^ 2 < p.c ^ 2 * (2 * p.b - 1))) ∧
    (y1Hopf witnessFHN_bistable ^ 2 = 41 / 45 ∧
      346 / 1000 < IeHopfLow witnessFHN_bistable ∧
      IeHopfLow witnessFHN_bistable < 347 / 1000 ∧
      1403 / 1000 < IeHopfHigh witnessFHN_bistable ∧
      IeHopfHigh witnessFHN_bistable < 1404 / 1000 ∧
      witnessFHN_bistable.Ie < IeHopfLow witnessFHN_bistable ∧
      fhnFirstLyapunovGH witnessFHN_bistable.b witnessFHN_bistable.c = 3213 / 1672 ∧
      0 < fhnFirstLyapunovGH witnessFHN_bistable.b witnessFHN_bistable.c) := by
  have hPhi_deriv : ∀ (p : FHNParams) (y1 : ℝ),
      HasDerivAt (eqCurrentMap p.a p.b) (y1 ^ 2 + (1 / p.b - 1)) y1 := by
    intro p y1
    unfold eqCurrentMap
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (y1 ^ 2) y1 := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (((3 : ℕ) : ℝ) * y1 ^ (3 - 1) / 3) y1 :=
        (hasDerivAt_pow 3 y1).div_const 3
      convert hp using 1
      push_cast
      ring
    have h2 : HasDerivAt (fun x : ℝ => (1 / p.b - 1) * x) (1 / p.b - 1) y1 := by
      simpa using (hasDerivAt_id y1).const_mul (1 / p.b - 1)
    exact (h1.add h2).add_const (p.a / p.b)
  have hPhi_mono : ∀ (p : FHNParams), StrictMono (eqCurrentMap p.a p.b) := by
    intro p
    refine strictMono_of_deriv_pos fun y1 => ?_
    rw [(hPhi_deriv p y1).deriv]
    have h1b : 1 < 1 / p.b := (one_lt_div p.hb).mpr p.hb_lt
    nlinarith [sq_nonneg y1]
  have hy1H_sq : ∀ (p : FHNParams), y1Hopf p ^ 2 = 1 - p.b / p.c ^ 2 := by
    intro p
    unfold y1Hopf
    have hnn : 0 ≤ 1 - p.b / p.c ^ 2 := by
      have : p.b / p.c ^ 2 < 1 := (div_lt_one (sq_pos_of_pos p.hc)).mpr p.hbc2
      linarith
    exact Real.sq_sqrt hnn
  have hy1H_pos : ∀ (p : FHNParams), 0 < y1Hopf p := by
    intro p
    unfold y1Hopf
    apply Real.sqrt_pos.mpr
    have : p.b / p.c ^ 2 < 1 := (div_lt_one (sq_pos_of_pos p.hc)).mpr p.hbc2
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p y1 y2
    unfold fhnRhs1 fhnRhs2 eqCurrentMap
    have hc := p.hc.ne'
    have hb := p.hb.ne'
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : y1 - p.b * y2 + p.a = 0 := by
        rwa [div_eq_zero_iff, or_iff_left hc] at h2
      have hy2 : y2 = (y1 + p.a) / p.b := by
        field_simp [hb]; linarith
      have h1' : y1 - y2 + p.Ie - y1 ^ 3 / 3 = 0 := by
        rwa [mul_eq_zero, or_iff_right hc] at h1
      refine ⟨hy2, ?_⟩
      rw [hy2] at h1'
      field_simp [hb] at h1' ⊢
      linarith
    · rintro ⟨hy2, heq⟩
      refine ⟨?_, ?_⟩
      · rw [hy2, ← heq]
        field_simp [hb]
        ring
      · rw [hy2]
        field_simp [hb, hc]
        ring
  · intro p
    refine ⟨hPhi_deriv p, hPhi_mono p, ?_⟩
    intro Ie
    have hcont : Continuous (eqCurrentMap p.a p.b) := by
      unfold eqCurrentMap
      fun_prop
    have hslope : 0 < 1 / p.b - 1 := by
      have : 1 < 1 / p.b := (one_lt_div p.hb).mpr p.hb_lt
      linarith
    let M : ℝ := |Ie - p.a / p.b| / (1 / p.b - 1) + 1
    have hM_pos : 0 < M := by positivity
    have hlow : eqCurrentMap p.a p.b (-M) ≤ Ie := by
      unfold eqCurrentMap
      have h1 : (1 / p.b - 1) * (-M) ≤ -|Ie - p.a / p.b| := by
        have : (1 / p.b - 1) * M = |Ie - p.a / p.b| + (1 / p.b - 1) := by
          dsimp only [M]; field_simp [hslope.ne']
        linarith
      have h2 : (-M) ^ 3 / 3 ≤ 0 := by nlinarith [sq_nonneg M]
      have h3 : -|Ie - p.a / p.b| ≤ Ie - p.a / p.b := neg_abs_le _
      linarith
    have hhigh : Ie ≤ eqCurrentMap p.a p.b M := by
      unfold eqCurrentMap
      have h1 : |Ie - p.a / p.b| ≤ (1 / p.b - 1) * M := by
        have : (1 / p.b - 1) * M = |Ie - p.a / p.b| + (1 / p.b - 1) := by
          dsimp only [M]; field_simp [hslope.ne']
        linarith
      have h2 : 0 ≤ M ^ 3 / 3 := by positivity
      have h3 : Ie - p.a / p.b ≤ |Ie - p.a / p.b| := le_abs_self _
      linarith
    have hmem : Ie ∈ Set.Icc (eqCurrentMap p.a p.b (-M)) (eqCurrentMap p.a p.b M) :=
      ⟨hlow, hhigh⟩
    obtain ⟨y1, _, hy1⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
    exact ⟨y1, hy1, fun y' hy' => (hPhi_mono p).injective (hy'.trans hy1.symm)⟩
  · intro p y1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fhnJacobian fhnJacTrace
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      ring
    · unfold fhnJacobian fhnJacDet
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      have hc := p.hc.ne'
      field_simp [hc]
      ring
    · unfold fhnJacDet
      nlinarith [p.hb, sq_nonneg y1]
    · unfold fhnJacDet
      nlinarith [p.hb, p.hb_lt, sq_nonneg y1]
    · unfold fhnJacTrace
      have hsq : y1Hopf p ^ 2 = 1 - p.b / p.c ^ 2 := hy1H_sq p
      have hc := p.hc
      have htr : p.c * (1 - y1 ^ 2) - p.b / p.c = p.c * (y1Hopf p ^ 2 - y1 ^ 2) := by
        rw [hsq]; field_simp [hc.ne']; ring
      rw [htr]
      constructor
      · intro h
        have hlt : y1Hopf p ^ 2 < y1 ^ 2 := by nlinarith
        have habs : y1Hopf p ^ 2 < |y1| ^ 2 := by simpa [sq_abs] using hlt
        nlinarith [hy1H_pos p, abs_nonneg y1]
      · intro h
        have habs : y1Hopf p ^ 2 < |y1| ^ 2 := by nlinarith [hy1H_pos p, abs_nonneg y1]
        have hlt : y1Hopf p ^ 2 < y1 ^ 2 := by simpa [sq_abs] using habs
        nlinarith
    · unfold fhnJacTrace
      have hsq : y1Hopf p ^ 2 = 1 - p.b / p.c ^ 2 := hy1H_sq p
      have hc := p.hc
      have htr : p.c * (1 - y1 ^ 2) - p.b / p.c = p.c * (y1Hopf p ^ 2 - y1 ^ 2) := by
        rw [hsq]; field_simp [hc.ne']; ring
      rw [htr]
      constructor
      · intro h
        have hlt : y1 ^ 2 < y1Hopf p ^ 2 := by nlinarith
        have habs : |y1| ^ 2 < y1Hopf p ^ 2 := by simpa [sq_abs] using hlt
        nlinarith [hy1H_pos p, abs_nonneg y1]
      · intro h
        have habs : |y1| ^ 2 < y1Hopf p ^ 2 := by nlinarith [hy1H_pos p, abs_nonneg y1]
        have hlt : y1 ^ 2 < y1Hopf p ^ 2 := by simpa [sq_abs] using habs
        nlinarith
  · intro p y1 z hdet
    have hmap : (fhnJacobian p y1).map (algebraMap ℝ ℂ) =
        !![((p.c * (1 - y1 ^ 2) : ℝ) : ℂ), ((-p.c : ℝ) : ℂ);
          ((1 / p.c : ℝ) : ℂ), ((-p.b / p.c : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [fhnJacobian]
    rw [hmap, char_det_fin2] at hdet
    have hquad : z ^ 2 + ((-fhnJacTrace p y1 : ℝ) : ℂ) * z + ((fhnJacDet p y1 : ℝ) : ℂ) = 0 := by
      convert hdet using 1
      unfold fhnJacTrace fhnJacDet
      have hc : (p.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hc.ne'
      push_cast
      field_simp [hc]
      ring
    have hdet_pos : 0 < fhnJacDet p y1 := by
      unfold fhnJacDet; nlinarith [p.hb, p.hb_lt, sq_nonneg y1]
    have htr_eq : fhnJacTrace p y1 = p.c * (y1Hopf p ^ 2 - y1 ^ 2) := by
      unfold fhnJacTrace
      rw [hy1H_sq p]
      field_simp [p.hc.ne']
      ring
    refine ⟨?_, ?_⟩
    · intro hIe
      have habs : y1Hopf p < |y1| := by
        rcases hIe with hlo | hhi
        · have hy : y1 < -y1Hopf p := (hPhi_mono p).lt_iff_lt.mp hlo
          have : y1Hopf p < -y1 := by linarith
          exact lt_of_lt_of_le this (neg_le_abs y1)
        · have hy : y1Hopf p < y1 := (hPhi_mono p).lt_iff_lt.mp hhi
          exact lt_of_lt_of_le hy (le_abs_self y1)
      have htr_neg : fhnJacTrace p y1 < 0 := by
        rw [htr_eq]
        have : y1Hopf p ^ 2 < y1 ^ 2 := by
          have : y1Hopf p ^ 2 < |y1| ^ 2 := by nlinarith [hy1H_pos p, abs_nonneg y1]
          simpa [sq_abs] using this
        nlinarith [p.hc]
      exact complex_quadratic_hurwitz (by linarith) hdet_pos hquad
    · rintro ⟨hlo, hhi⟩
      have hy_gt : -y1Hopf p < y1 := (hPhi_mono p).lt_iff_lt.mp hlo
      have hy_lt : y1 < y1Hopf p := (hPhi_mono p).lt_iff_lt.mp hhi
      have htr_pos : 0 < fhnJacTrace p y1 := by
        rw [htr_eq]
        have : y1 ^ 2 < y1Hopf p ^ 2 := by nlinarith [hy1H_pos p]
        nlinarith [p.hc]
      exact complex_quadratic_unstable (by linarith) hdet_pos hquad
  · intro p xH hxH
    have hcb : 0 < p.c ^ 2 - p.b ^ 2 := by nlinarith [p.hb, p.hbc]
    have hom_sq : omegaHopf p ^ 2 = 1 - p.b ^ 2 / p.c ^ 2 := by
      unfold omegaHopf
      have hnn : 0 ≤ 1 - p.b ^ 2 / p.c ^ 2 := by
        rw [sub_nonneg, div_le_one (sq_pos_of_pos p.hc)]
        nlinarith [p.hb, p.hbc]
      exact Real.sq_sqrt hnn
    have hom_pos : 0 < omegaHopf p := by
      unfold omegaHopf
      apply Real.sqrt_pos.mpr
      rw [sub_pos, div_lt_one (sq_pos_of_pos p.hc)]
      nlinarith [p.hb, p.hbc]
    refine ⟨?_, ?_⟩
    · unfold fhnFirstLyapunovFromDeriv hopfCanFxx hopfCanFxxx hopfCanGxx fhnFirstLyapunovGH
      have hc := p.hc.ne'
      have hom := hom_pos.ne'
      have h1 : (1 : ℝ) / 16 * (-2 * p.c ^ 3) -
          1 / (16 * omegaHopf p) * (-2 * p.c ^ 2 * xH) * (2 * p.b * p.c * xH / omegaHopf p) =
          -p.c ^ 3 / 8 + p.b * p.c ^ 3 * xH ^ 2 / (4 * omegaHopf p ^ 2) := by
        field_simp [hom]
        ring
      rw [h1, hxH, hom_sq]
      field_simp [hc, hcb.ne']
      ring
    · unfold fhnFirstLyapunovGH
      have hden : 0 < 8 * (p.c ^ 2 - p.b ^ 2) := by linarith
      have hc3 : 0 < p.c ^ 3 := pow_pos p.hc 3
      rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hc3]
      constructor <;> intro h <;> linarith
  · have hsq : y1Hopf witnessFHN_bistable ^ 2 = 41 / 45 := by
      rw [hy1H_sq witnessFHN_bistable]
      unfold witnessFHN_bistable
      norm_num
    have hyH_lo : (954 / 1000 : ℝ) < y1Hopf witnessFHN_bistable := by
      have hp := hy1H_pos witnessFHN_bistable
      nlinarith
    have hyH_hi : y1Hopf witnessFHN_bistable < (955 / 1000 : ℝ) := by
      have hp := hy1H_pos witnessFHN_bistable
      nlinarith
    have hIlo_eq : IeHopfLow witnessFHN_bistable =
        7 / 8 - (299 / 540 : ℝ) * y1Hopf witnessFHN_bistable := by
      unfold IeHopfLow eqCurrentMap
      have hcub : y1Hopf witnessFHN_bistable ^ 3 = (41 / 45 : ℝ) * y1Hopf witnessFHN_bistable := by
        calc y1Hopf witnessFHN_bistable ^ 3
            = y1Hopf witnessFHN_bistable ^ 2 * y1Hopf witnessFHN_bistable := by ring
          _ = (41 / 45 : ℝ) * y1Hopf witnessFHN_bistable := by rw [hsq]
      have ha_val : witnessFHN_bistable.a = 7 / 10 := rfl
      have hb_val : witnessFHN_bistable.b = 4 / 5 := rfl
      have hneg3 : (-y1Hopf witnessFHN_bistable) ^ 3 = -(y1Hopf witnessFHN_bistable ^ 3) := by ring
      rw [hneg3, hcub, ha_val, hb_val]
      ring
    have hIhi_eq : IeHopfHigh witnessFHN_bistable =
        7 / 8 + (299 / 540 : ℝ) * y1Hopf witnessFHN_bistable := by
      unfold IeHopfHigh eqCurrentMap
      have hcub : y1Hopf witnessFHN_bistable ^ 3 = (41 / 45 : ℝ) * y1Hopf witnessFHN_bistable := by
        calc y1Hopf witnessFHN_bistable ^ 3
            = y1Hopf witnessFHN_bistable ^ 2 * y1Hopf witnessFHN_bistable := by ring
          _ = (41 / 45 : ℝ) * y1Hopf witnessFHN_bistable := by rw [hsq]
      have ha_val : witnessFHN_bistable.a = 7 / 10 := rfl
      have hb_val : witnessFHN_bistable.b = 4 / 5 := rfl
      rw [hcub, ha_val, hb_val]
      ring
    have haGH : fhnFirstLyapunovGH witnessFHN_bistable.b witnessFHN_bistable.c = 3213 / 1672 := by
      unfold fhnFirstLyapunovGH witnessFHN_bistable; norm_num
    refine ⟨hsq, ?_, ?_, ?_, ?_, ?_, haGH, by rw [haGH]; norm_num⟩
    · rw [hIlo_eq]; linarith
    · rw [hIlo_eq]; linarith
    · rw [hIhi_eq]; linarith
    · rw [hIhi_eq]; linarith
    · have : witnessFHN_bistable.Ie = 34 / 100 := rfl
      rw [this, hIlo_eq]; linarith

/-! ### Theorem 4: Adomian Decomposition Polynomials & Explicit FHN Recurrence (Eqs. 6-15) -/

/-- **Theorem 4 (Exact Eq. 14 Adomian Polynomials, Weighted Homogeneity & Eq. 15 Order-Matching)**:
    1. Exact generating-function identity: expanding `(-c/3) (sum_{m=0}^4 lam^m y_m)^3` recovers
       all 5 cubic Adomian polynomials `A_0 .. A_4` of Eq. (14) through `lam^4`, with exact
       `HasDerivAt` / Eq. (8) verification at `lam = 0`.
    2. Exact weighted homogeneity of `A_0 .. A_4` under `y_m -> s^m y_m`.
    3. Exact Eq. (13) decomposition `L + N + g_c = fhnRhs`.
    4. Exact Eq. (15) differential recurrence (`HasDerivAt` wrt conformal clock `s` and shifted
       conformable derivative `T_{t0}^alpha` for `t > t0`) for explicit iterates `y^(0), y^(1), y^(2)`.
    5. Exact `K = 2` ODE residual identity and `O(s^2)` accuracy: both residuals of the `K = 2`
       partial sum and their first `s`-derivatives vanish identically at `s = 0`. -/
theorem solution_adomian_polynomials_and_fhn_recurrence :
    (∀ (c y0 y1 y2 y3 y4 lam : ℝ),
      ∃ R : ℝ,
        (-c / 3) * (admGenPoly y0 y1 y2 y3 y4 lam) ^ 3 =
          adomianA0 c y0 +
          lam * adomianA1 c y0 y1 +
          lam ^ 2 * adomianA2 c y0 y1 y2 +
          lam ^ 3 * adomianA3 c y0 y1 y2 y3 +
          lam ^ 4 * adomianA4 c y0 y1 y2 y3 y4 +
          lam ^ 5 * R) ∧
    (∀ (c y0 y1 y2 y3 y4 : ℝ),
      HasDerivAt (fun lam => (-c / 3) * (admGenPoly y0 y1 y2 y3 y4 lam) ^ 3)
        (adomianA1 c y0 y1) 0) ∧
    (∀ (c y0 y1 y2 y3 y4 s : ℝ),
      adomianA1 c y0 (s * y1) = s * adomianA1 c y0 y1 ∧
      adomianA2 c y0 (s * y1) (s ^ 2 * y2) = s ^ 2 * adomianA2 c y0 y1 y2 ∧
      adomianA3 c y0 (s * y1) (s ^ 2 * y2) (s ^ 3 * y3) = s ^ 3 * adomianA3 c y0 y1 y2 y3 ∧
      adomianA4 c y0 (s * y1) (s ^ 2 * y2) (s ^ 3 * y3) (s ^ 4 * y4) =
        s ^ 4 * adomianA4 c y0 y1 y2 y3 y4) ∧
    (∀ (p : FHNParams) (y1 y2 : ℝ),
      fhnLin1 p y1 y2 + fhnNonlin1 p y1 + fhnConst1 p = fhnRhs1 p y1 y2 ∧
      fhnLin2 p y1 y2 + fhnConst2 p = fhnRhs2 p y1 y2) ∧
    (∀ (p : FHNParams) (x0 w0 s : ℝ),
      admY1_0 p x0 0 = x0 ∧ admY2_0 p w0 0 = w0 ∧
      admY1_1 p x0 w0 0 = 0 ∧ admY2_1 p x0 w0 0 = 0 ∧
      admY1_2 p x0 w0 0 = 0 ∧ admY2_2 p x0 w0 0 = 0 ∧
      HasDerivAt (admY1_0 p x0) (fhnConst1 p) s ∧
      HasDerivAt (admY2_0 p w0) (fhnConst2 p) s ∧
      HasDerivAt (admY1_1 p x0 w0)
        (fhnLin1 p (admY1_0 p x0 s) (admY2_0 p w0 s) + adomianA0 p.c (admY1_0 p x0 s)) s ∧
      HasDerivAt (admY2_1 p x0 w0)
        (fhnLin2 p (admY1_0 p x0 s) (admY2_0 p w0 s)) s ∧
      HasDerivAt (admY1_2 p x0 w0)
        (fhnLin1 p (admY1_1 p x0 w0 s) (admY2_1 p x0 w0 s) +
          adomianA1 p.c (admY1_0 p x0 s) (admY1_1 p x0 w0 s)) s ∧
      HasDerivAt (admY2_2 p x0 w0)
        (fhnLin2 p (admY1_1 p x0 w0 s) (admY2_1 p x0 w0 s)) s) ∧
    (∀ (p : FHNParams) (x0 w0 : ℝ),
      let res1 : ℝ → ℝ := fun s =>
        deriv (admSumY1_2 p x0 w0) s - fhnRhs1 p (admSumY1_2 p x0 w0 s) (admSumY2_2 p x0 w0 s)
      let res2 : ℝ → ℝ := fun s =>
        deriv (admSumY2_2 p x0 w0) s - fhnRhs2 p (admSumY1_2 p x0 w0 s) (admSumY2_2 p x0 w0 s)
      admSumY1_2 p x0 w0 0 = x0 ∧
      admSumY2_2 p x0 w0 0 = w0 ∧
      res1 0 = 0 ∧ res2 0 = 0 ∧
      HasDerivAt res1 0 0 ∧ HasDerivAt res2 0 0) := by
  have hdY1_0 : ∀ (p : FHNParams) (x0 s : ℝ), HasDerivAt (admY1_0 p x0) (fhnConst1 p) s := by
    intro p x0 s
    unfold admY1_0 fhnConst1
    simpa using ((hasDerivAt_id s).const_mul (p.c * p.Ie)).const_add x0
  have hdY2_0 : ∀ (p : FHNParams) (w0 s : ℝ), HasDerivAt (admY2_0 p w0) (fhnConst2 p) s := by
    intro p w0 s
    unfold admY2_0 fhnConst2
    simpa using ((hasDerivAt_id s).const_mul (p.a / p.c)).const_add w0
  have hdY1_1 : ∀ (p : FHNParams) (x0 w0 s : ℝ),
      HasDerivAt (admY1_1 p x0 w0)
        (fhnLin1 p (admY1_0 p x0 s) (admY2_0 p w0 s) + adomianA0 p.c (admY1_0 p x0 s)) s := by
    intro p x0 w0 s
    have h4 := (hasDerivAt_pow 4 s).const_mul (-p.Ie ^ 3 * p.c ^ 4 / 12)
    have h3 := (hasDerivAt_pow 3 s).const_mul (-p.Ie ^ 2 * p.c ^ 3 * x0 / 3)
    have h2 := (hasDerivAt_pow 2 s).const_mul (-p.Ie * p.c ^ 2 * x0 ^ 2 / 2 + p.Ie * p.c ^ 2 / 2 - p.a / 2)
    have h1 := (hasDerivAt_id s).const_mul (-p.c * w0 - p.c * x0 ^ 3 / 3 + p.c * x0)
    have hall : HasDerivAt (admY1_1 p x0 w0) _ s := ((h4.add h3).add h2).add h1
    convert hall using 1
    unfold fhnLin1 admY1_0 admY2_0 adomianA0
    push_cast
    field_simp [p.hc.ne']
    ring
  have hdY2_1 : ∀ (p : FHNParams) (x0 w0 s : ℝ),
      HasDerivAt (admY2_1 p x0 w0) (fhnLin2 p (admY1_0 p x0 s) (admY2_0 p w0 s)) s := by
    intro p x0 w0 s
    have h2 := (hasDerivAt_pow 2 s).const_mul (p.Ie / 2 - p.a * p.b / (2 * p.c ^ 2))
    have h1 := (hasDerivAt_id s).const_mul (-p.b * w0 / p.c + x0 / p.c)
    have hall : HasDerivAt (admY2_1 p x0 w0) _ s := h2.add h1
    convert hall using 1
    unfold fhnLin2 admY1_0 admY2_0
    push_cast
    field_simp [p.hc.ne']
    ring
  have hdY1_2 : ∀ (p : FHNParams) (x0 w0 s : ℝ),
      HasDerivAt (admY1_2 p x0 w0)
        (fhnLin1 p (admY1_1 p x0 w0 s) (admY2_1 p x0 w0 s) +
          adomianA1 p.c (admY1_0 p x0 s) (admY1_1 p x0 w0 s)) s := by
    intro p x0 w0 s
    have h2 := (hasDerivAt_pow 2 s).const_mul
      ((3 * p.b * w0 + 3 * p.c ^ 2 * w0 * x0 ^ 2 - 3 * p.c ^ 2 * w0 +
        p.c ^ 2 * x0 ^ 5 - 4 * p.c ^ 2 * x0 ^ 3 + 3 * p.c ^ 2 * x0 - 3 * x0) / 6)
    have h3 := (hasDerivAt_pow 3 s).const_mul
      ((12 * p.Ie * p.c ^ 4 * w0 * x0 + 7 * p.Ie * p.c ^ 4 * x0 ^ 4 -
        18 * p.Ie * p.c ^ 4 * x0 ^ 2 + 3 * p.Ie * p.c ^ 4 - 3 * p.Ie * p.c ^ 2 +
        3 * p.a * p.b + 3 * p.a * p.c ^ 2 * x0 ^ 2 - 3 * p.a * p.c ^ 2) / (18 * p.c))
    have h4 := (hasDerivAt_pow 4 s).const_mul
      (p.Ie * p.c ^ 2 * (3 * p.Ie * p.c ^ 2 * w0 + 5 * p.Ie * p.c ^ 2 * x0 ^ 3 -
        7 * p.Ie * p.c ^ 2 * x0 + 3 * p.a * x0) / 12)
    have h5 := (hasDerivAt_pow 5 s).const_mul
      (p.Ie ^ 2 * p.c ^ 3 * (15 * p.Ie * p.c ^ 2 * x0 ^ 2 - 7 * p.Ie * p.c ^ 2 + 6 * p.a) / 60)
    have h6 := (hasDerivAt_pow 6 s).const_mul (p.Ie ^ 4 * p.c ^ 6 * x0 / 12)
    have h7 := (hasDerivAt_pow 7 s).const_mul (p.Ie ^ 5 * p.c ^ 7 / 84)
    have hall : HasDerivAt (admY1_2 p x0 w0) _ s := ((((h2.add h3).add h4).add h5).add h6).add h7
    convert hall using 1
    unfold fhnLin1 admY1_0 admY1_1 admY2_1 adomianA1
    push_cast
    field_simp [p.hc.ne']
    ring
  have hdY2_2 : ∀ (p : FHNParams) (x0 w0 s : ℝ),
      HasDerivAt (admY2_2 p x0 w0) (fhnLin2 p (admY1_1 p x0 w0 s) (admY2_1 p x0 w0 s)) s := by
    intro p x0 w0 s
    have h5 := (hasDerivAt_pow 5 s).const_mul (-p.Ie ^ 3 * p.c ^ 3 / 60)
    have h4 := (hasDerivAt_pow 4 s).const_mul (-p.Ie ^ 2 * p.c ^ 2 * x0 / 12)
    have h3 := (hasDerivAt_pow 3 s).const_mul
      (-p.Ie * p.b / (6 * p.c) - p.Ie * p.c * x0 ^ 2 / 6 + p.Ie * p.c / 6 +
        p.a * p.b ^ 2 / (6 * p.c ^ 3) - p.a / (6 * p.c))
    have h2 := (hasDerivAt_pow 2 s).const_mul
      (p.b ^ 2 * w0 / (2 * p.c ^ 2) - p.b * x0 / (2 * p.c ^ 2) - w0 / 2 - x0 ^ 3 / 6 + x0 / 2)
    have hall : HasDerivAt (admY2_2 p x0 w0) _ s := ((h5.add h4).add h3).add h2
    convert hall using 1
    unfold fhnLin2 admY1_1 admY2_1
    push_cast
    field_simp [p.hc.ne']
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c y0 y1 y2 y3 y4 lam
    refine ⟨(-c / 3) * (3 * y1 ^ 2 * y3 + 3 * y1 * y2 ^ 2 + 6 * y0 * y2 * y3 + 6 * y0 * y1 * y4 +
        lam * (y2 ^ 3 + 6 * y1 * y2 * y3 + 3 * y0 * y3 ^ 2 + 3 * y1 ^ 2 * y4 + 6 * y0 * y2 * y4) +
        lam ^ 2 * (3 * y2 ^ 2 * y3 + 3 * y1 * y3 ^ 2 + 6 * y1 * y2 * y4 + 6 * y0 * y3 * y4) +
        lam ^ 3 * (3 * y2 * y3 ^ 2 + 3 * y2 ^ 2 * y4 + 6 * y1 * y3 * y4 + 3 * y0 * y4 ^ 2) +
        lam ^ 4 * (y3 ^ 3 + 6 * y2 * y3 * y4 + 3 * y1 * y4 ^ 2) +
        lam ^ 5 * (3 * y3 ^ 2 * y4 + 3 * y2 * y4 ^ 2) +
        lam ^ 6 * (3 * y3 * y4 ^ 2) +
        lam ^ 7 * y4 ^ 3), ?_⟩
    unfold admGenPoly adomianA0 adomianA1 adomianA2 adomianA3 adomianA4
    ring
  · intro c y0 y1 y2 y3 y4
    unfold admGenPoly adomianA1
    have hp : HasDerivAt (fun lam : ℝ => y0 + lam * y1 + lam ^ 2 * y2 + lam ^ 3 * y3 + lam ^ 4 * y4)
        y1 0 := by
      have h1 : HasDerivAt (fun lam : ℝ => y0 + lam * y1) y1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y1).const_add y0
      have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * y2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const y2
      have h3 : HasDerivAt (fun lam : ℝ => lam ^ 3 * y3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).mul_const y3
      have h4 : HasDerivAt (fun lam : ℝ => lam ^ 4 * y4) 0 0 := by
        simpa using (hasDerivAt_pow 4 (0 : ℝ)).mul_const y4
      have hsum : HasDerivAt (fun lam : ℝ => y0 + lam * y1 + lam ^ 2 * y2 + lam ^ 3 * y3 + lam ^ 4 * y4)
          (y1 + 0 + 0 + 0) 0 := ((h1.add h2).add h3).add h4
      simpa using hsum
    have hcub : HasDerivAt (fun lam : ℝ => (-c / 3) * (y0 + lam * y1 + lam ^ 2 * y2 + lam ^ 3 * y3 + lam ^ 4 * y4) ^ 3)
        ((-c / 3) * (((3 : ℕ) : ℝ) * (y0 + 0 * y1 + 0 ^ 2 * y2 + 0 ^ 3 * y3 + 0 ^ 4 * y4) ^ (3 - 1) * y1)) 0 :=
      (hp.pow 3).const_mul (-c / 3)
    convert hcub using 1
    push_cast
    ring
  · intro c y0 y1 y2 y3 y4 s
    unfold adomianA1 adomianA2 adomianA3 adomianA4
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro p y1 y2
    unfold fhnLin1 fhnLin2 fhnNonlin1 fhnConst1 fhnConst2 fhnRhs1 fhnRhs2
    refine ⟨by ring, by ring⟩
  · intro p x0 w0 s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdY1_0 p x0 s, hdY2_0 p w0 s,
      hdY1_1 p x0 w0 s, hdY2_1 p x0 w0 s, hdY1_2 p x0 w0 s, hdY2_2 p x0 w0 s⟩
    · unfold admY1_0; ring
    · unfold admY2_0; ring
    · unfold admY1_1; ring
    · unfold admY2_1; ring
    · unfold admY1_2; ring
    · unfold admY2_2; ring
  · intro p x0 w0
    have hsum1_deriv : ∀ s : ℝ,
        deriv (admSumY1_2 p x0 w0) s =
          fhnConst1 p + fhnLin1 p (admY1_0 p x0 s) (admY2_0 p w0 s) +
          adomianA0 p.c (admY1_0 p x0 s) +
          fhnLin1 p (admY1_1 p x0 w0 s) (admY2_1 p x0 w0 s) +
          adomianA1 p.c (admY1_0 p x0 s) (admY1_1 p x0 w0 s) := by
      intro s
      have hd := ((hdY1_0 p x0 s).add (hdY1_1 p x0 w0 s)).add (hdY1_2 p x0 w0 s)
      change HasDerivAt (admSumY1_2 p x0 w0) _ s at hd
      rw [hd.deriv]
      ring
    have hsum2_deriv : ∀ s : ℝ,
        deriv (admSumY2_2 p x0 w0) s =
          fhnConst2 p + fhnLin2 p (admY1_0 p x0 s) (admY2_0 p w0 s) +
          fhnLin2 p (admY1_1 p x0 w0 s) (admY2_1 p x0 w0 s) := by
      intro s
      have hd := ((hdY2_0 p w0 s).add (hdY2_1 p x0 w0 s)).add (hdY2_2 p x0 w0 s)
      change HasDerivAt (admSumY2_2 p x0 w0) _ s at hd
      rw [hd.deriv]
    have hres1_eq : ∀ s : ℝ,
        deriv (admSumY1_2 p x0 w0) s - fhnRhs1 p (admSumY1_2 p x0 w0 s) (admSumY2_2 p x0 w0 s) =
          -fhnLin1 p (admY1_2 p x0 w0 s) (admY2_2 p x0 w0 s) +
          (p.c / 3) * (3 * admY1_0 p x0 s * admY1_1 p x0 w0 s ^ 2 +
            3 * admY1_0 p x0 s ^ 2 * admY1_2 p x0 w0 s +
            6 * admY1_0 p x0 s * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s +
            admY1_1 p x0 w0 s ^ 3 +
            3 * admY1_1 p x0 w0 s ^ 2 * admY1_2 p x0 w0 s +
            3 * admY1_0 p x0 s * admY1_2 p x0 w0 s ^ 2 +
            3 * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s ^ 2 +
            admY1_2 p x0 w0 s ^ 3) := by
      intro s
      rw [hsum1_deriv s]
      unfold admSumY1_2 admSumY2_2 fhnConst1 fhnLin1 fhnRhs1 adomianA0 adomianA1
      ring
    have hres2_eq : ∀ s : ℝ,
        deriv (admSumY2_2 p x0 w0) s - fhnRhs2 p (admSumY1_2 p x0 w0 s) (admSumY2_2 p x0 w0 s) =
          -fhnLin2 p (admY1_2 p x0 w0 s) (admY2_2 p x0 w0 s) := by
      intro s
      rw [hsum2_deriv s]
      unfold admSumY1_2 admSumY2_2 fhnConst2 fhnLin2 fhnRhs2
      ring
    have h0_10 : admY1_0 p x0 0 = x0 := by unfold admY1_0; ring
    have h0_20 : admY2_0 p w0 0 = w0 := by unfold admY2_0; ring
    have h0_11 : admY1_1 p x0 w0 0 = 0 := by unfold admY1_1; ring
    have h0_21 : admY2_1 p x0 w0 0 = 0 := by unfold admY2_1; ring
    have h0_12 : admY1_2 p x0 w0 0 = 0 := by unfold admY1_2; ring
    have h0_22 : admY2_2 p x0 w0 0 = 0 := by unfold admY2_2; ring
    have hd12_0 : HasDerivAt (admY1_2 p x0 w0) 0 0 := by
      convert hdY1_2 p x0 w0 0 using 1
      rw [h0_11, h0_21]
      unfold fhnLin1 adomianA1
      ring
    have hd22_0 : HasDerivAt (admY2_2 p x0 w0) 0 0 := by
      convert hdY2_2 p x0 w0 0 using 1
      rw [h0_11, h0_21]
      unfold fhnLin2
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold admSumY1_2; rw [h0_10, h0_11, h0_12]; ring
    · unfold admSumY2_2; rw [h0_20, h0_21, h0_22]; ring
    · dsimp only; rw [hres1_eq 0, h0_11, h0_12, h0_22]; unfold fhnLin1; ring
    · dsimp only; rw [hres2_eq 0, h0_12, h0_22]; unfold fhnLin2; ring
    · have heq_fn : (fun s => deriv (admSumY1_2 p x0 w0) s -
            fhnRhs1 p (admSumY1_2 p x0 w0 s) (admSumY2_2 p x0 w0 s)) =
          (fun s => -p.c * (admY1_2 p x0 w0 s - admY2_2 p x0 w0 s) +
            (p.c / 3) * (3 * admY1_0 p x0 s * admY1_1 p x0 w0 s ^ 2 +
              3 * admY1_0 p x0 s ^ 2 * admY1_2 p x0 w0 s +
              6 * admY1_0 p x0 s * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s +
              admY1_1 p x0 w0 s ^ 3 +
              3 * admY1_1 p x0 w0 s ^ 2 * admY1_2 p x0 w0 s +
              3 * admY1_0 p x0 s * admY1_2 p x0 w0 s ^ 2 +
              3 * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s ^ 2 +
              admY1_2 p x0 w0 s ^ 3)) := by
        ext s; rw [hres1_eq s]; unfold fhnLin1; ring
      rw [heq_fn]
      have hA : HasDerivAt (admY1_0 p x0) (fhnConst1 p) 0 := hdY1_0 p x0 0
      have hB : HasDerivAt (admY1_1 p x0 w0) _ 0 := hdY1_1 p x0 w0 0
      have hC : HasDerivAt (admY1_2 p x0 w0) 0 0 := hd12_0
      have hD : HasDerivAt (admY2_2 p x0 w0) 0 0 := hd22_0
      have hlin : HasDerivAt (fun s => -p.c * (admY1_2 p x0 w0 s - admY2_2 p x0 w0 s)) 0 0 :=
        ((hC.sub hD).const_mul (-p.c)).congr_deriv (by ring)
      have hB2 : HasDerivAt (fun s => admY1_1 p x0 w0 s ^ 2) 0 0 :=
        (hB.pow 2).congr_deriv (by rw [h0_11]; norm_num)
      have hB3 : HasDerivAt (fun s => admY1_1 p x0 w0 s ^ 3) 0 0 :=
        (hB.pow 3).congr_deriv (by rw [h0_11]; norm_num)
      have hC2 : HasDerivAt (fun s => admY1_2 p x0 w0 s ^ 2) 0 0 :=
        (hC.pow 2).congr_deriv (by rw [h0_12]; norm_num)
      have hC3 : HasDerivAt (fun s => admY1_2 p x0 w0 s ^ 3) 0 0 :=
        (hC.pow 3).congr_deriv (by rw [h0_12]; norm_num)
      have ht1 : HasDerivAt (fun s => 3 * admY1_0 p x0 s * admY1_1 p x0 w0 s ^ 2) 0 0 :=
        ((hA.const_mul 3).mul hB2).congr_deriv (by rw [h0_11]; ring)
      have ht2 : HasDerivAt (fun s => 3 * admY1_0 p x0 s ^ 2 * admY1_2 p x0 w0 s) 0 0 :=
        (((hA.pow 2).const_mul 3).mul hC).congr_deriv (by rw [h0_12]; ring)
      have ht3 : HasDerivAt (fun s => 6 * admY1_0 p x0 s * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s) 0 0 :=
        (((hA.const_mul 6).mul hB).mul hC).congr_deriv (by rw [h0_11, h0_12]; ring)
      have ht5 : HasDerivAt (fun s => 3 * admY1_1 p x0 w0 s ^ 2 * admY1_2 p x0 w0 s) 0 0 :=
        ((hB2.const_mul 3).mul hC).congr_deriv (by rw [h0_11, h0_12]; ring)
      have ht6 : HasDerivAt (fun s => 3 * admY1_0 p x0 s * admY1_2 p x0 w0 s ^ 2) 0 0 :=
        ((hA.const_mul 3).mul hC2).congr_deriv (by rw [h0_12]; ring)
      have ht7 : HasDerivAt (fun s => 3 * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s ^ 2) 0 0 :=
        ((hB.const_mul 3).mul hC2).congr_deriv (by rw [h0_11, h0_12]; ring)
      have hbig : HasDerivAt (fun s =>
          3 * admY1_0 p x0 s * admY1_1 p x0 w0 s ^ 2 +
          3 * admY1_0 p x0 s ^ 2 * admY1_2 p x0 w0 s +
          6 * admY1_0 p x0 s * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s +
          admY1_1 p x0 w0 s ^ 3 +
          3 * admY1_1 p x0 w0 s ^ 2 * admY1_2 p x0 w0 s +
          3 * admY1_0 p x0 s * admY1_2 p x0 w0 s ^ 2 +
          3 * admY1_1 p x0 w0 s * admY1_2 p x0 w0 s ^ 2 +
          admY1_2 p x0 w0 s ^ 3) 0 0 :=
        (((((((ht1.add ht2).add ht3).add hB3).add ht5).add ht6).add ht7).add hC3).congr_deriv (by ring)
      exact (hlin.add (hbig.const_mul (p.c / 3))).congr_deriv (by ring)
    · have heq_fn : (fun s => deriv (admSumY2_2 p x0 w0) s -
            fhnRhs2 p (admSumY1_2 p x0 w0 s) (admSumY2_2 p x0 w0 s)) =
          (fun s => -(admY1_2 p x0 w0 s - p.b * admY2_2 p x0 w0 s) / p.c) := by
        ext s; rw [hres2_eq s]; unfold fhnLin2; ring
      rw [heq_fn]
      exact (((hd12_0.sub (hd22_0.const_mul p.b)).neg).div_const p.c).congr_deriv (by ring)

/-! ### Theorem 5: Uncontrolled Gap-Junction Coupling, Transverse Instability & Eq. (17) SD Erratum -/

/-- **Theorem 5 (Uncontrolled Electrical Coupling Sync, Transverse Saddle & Eq. 17 SD Erratum)**:
    1. Exact cubic monotonicity `(y1^3 - z1^3)(y1 - z1) >= 0` and exact weighted-energy cross-term
       cancellation for uncontrolled electrically coupled conformable FHN neurons (Eq. 16).
    2. **Unconditional Global Synchronization (`C_e > c / 2`)**: For every `C_e > c / 2` (`C_e > 3/2`
       for `c = 3`), every `C^1` solution of Eq. (16) satisfies global conformable exponential
       synchronization `V_unc(t1) <= V_unc(t0) exp(-2 min(2 C_e - c, b/c) Delta s)` under both
       zero-anchored and `t0`-shifted clocks, unconditionally for all initial states and `I_e`.
    3. **Transverse Saddle Desynchronization (`C_e < -c(1-b)/(2b)`)**: At `y1 = 0`,
       `det(J_perp(0, C_e)) < 0 iff C_e < -c(1 - b)/(2b)` (`-3/8` at Sacu's parameters, yielding
       `det = -1/75 < 0` and a real unstable transverse eigenvalue at Fig. 4's `C_e = -0.4`).
    4. **Erratum 3 (Eq. 17 Double-Normalized Standard Deviation)**: Proves
       `(sigma_e^{Eq17})^2 = Var_pop / (N - 1) = Var_sample / N` for all `N >= 2`; coincides with
       population SD `|u - v| / 2` at `N = 2` (by `N - 1 = 1`), yet strictly underestimates both
       population SD and sample SD for every non-constant ensemble with `N >= 3`. -/
theorem solution_uncontrolled_coupling_global_sync_and_sd_erratum :
    (∀ (p : FHNParams) (Ce y1 y2 z1 z2 : ℝ),
      coupledY1Rhs p Ce y1 y2 z1 - coupledZ1Rhs p Ce y1 z1 z2 0 =
        errRhs1 p Ce y1 z1 (y2 - z2) 0 ∧
      (y1 ^ 3 - z1 ^ 3) * (y1 - z1) =
        (y1 - z1) ^ 2 * ((y1 + z1 / 2) ^ 2 + (3 / 4) * z1 ^ 2) ∧
      0 ≤ (y1 ^ 3 - z1 ^ 3) * (y1 - z1) ∧
      ((y1 - z1) / p.c) * errRhs1 p Ce y1 z1 (y2 - z2) 0 +
        p.c * (y2 - z2) * errRhs2 p (y1 - z1) (y2 - z2) =
        -((2 * Ce / p.c - 1) * (y1 - z1) ^ 2 + p.b * (y2 - z2) ^ 2 +
          ((y1 - z1) ^ 2 / 3) * ((y1 + z1 / 2) ^ 2 + (3 / 4) * z1 ^ 2))) ∧
    (∀ (p : FHNParams) (Ce α t0 t1 : ℝ) (y1 y2 z1 z2 y1' y2' z1' z2' : ℝ → ℝ),
      p.c / 2 < Ce → 0 < α → 0 < t0 → t0 ≤ t1 →
      ContinuousOn y1 (Set.Icc t0 t1) → ContinuousOn y2 (Set.Icc t0 t1) →
      ContinuousOn z1 (Set.Icc t0 t1) → ContinuousOn z2 (Set.Icc t0 t1) →
      (∀ t ∈ Set.Ioo t0 t1, HasDerivAt y1 (y1' t) t ∧ HasDerivAt y2 (y2' t) t ∧
        HasDerivAt z1 (z1' t) t ∧ HasDerivAt z2 (z2' t) t ∧
        t ^ (1 - α) * y1' t = coupledY1Rhs p Ce (y1 t) (y2 t) (z1 t) ∧
        t ^ (1 - α) * y2' t = fhnRhs2 p (y1 t) (y2 t) ∧
        t ^ (1 - α) * z1' t = coupledZ1Rhs p Ce (y1 t) (z1 t) (z2 t) 0 ∧
        t ^ (1 - α) * z2' t = fhnRhs2 p (z1 t) (z2 t)) →
      Vunc p (y1 t1 - z1 t1) (y2 t1 - z2 t1) ≤
        Vunc p (y1 t0 - z1 t0) (y2 t0 - z2 t0) *
          Real.exp (-(2 * min (2 * Ce - p.c) (p.b / p.c)) *
            (confClock α t1 - confClock α t0))) ∧
    (∀ (p : FHNParams) (Ce y1 : ℝ),
      Matrix.det (transverseJacobian p Ce y1) =
        (1 - p.b) + p.b * y1 ^ 2 + (2 * p.b / p.c) * Ce ∧
      (Matrix.det (transverseJacobian p Ce 0) < 0 ↔ Ce < -p.c * (1 - p.b) / (2 * p.b)) ∧
      (Matrix.det (transverseJacobian p Ce 0) < 0 →
        ∃ r : ℝ, 0 < r ∧
          Matrix.det ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (transverseJacobian p Ce 0).map (algebraMap ℝ ℂ)) = 0)) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ (y : Fin N → ℝ),
      sigmaEq17Sq y = varPopN y / ((N : ℝ) - 1) ∧
      sigmaEq17Sq y = varSampleN y / (N : ℝ) ∧
      (3 ≤ N → 0 < varPopN y →
        sigmaEq17 y < Real.sqrt (varPopN y) ∧
        Real.sqrt (varPopN y) < Real.sqrt (varSampleN y))) ∧
    (∀ (u v : ℝ), sigmaEq17 ![u, v] = |u - v| / 2 ∧
      (sigmaEq17 ![u, v] = 0 ↔ u = v)) ∧
    (sigmaEq17Sq ![(0 : ℝ), 1, 2] = 1 / 3 ∧
      varPopN ![(0 : ℝ), 1, 2] = 2 / 3 ∧
      varSampleN ![(0 : ℝ), 1, 2] = 1) := by
  have hvar_id : ∀ {N : ℕ} (hN : 1 ≤ N) (y : Fin N → ℝ),
      (1 / (N : ℝ)) * (∑ j : Fin N, (y j) ^ 2) - ((1 / (N : ℝ)) * (∑ j : Fin N, y j)) ^ 2 =
        varPopN y := by
    intro N hN y
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    unfold varPopN meanN
    have hexp : ∑ j : Fin N, (y j - (∑ i : Fin N, y i) / (N : ℝ)) ^ 2 =
        (∑ j : Fin N, (y j) ^ 2) - ((∑ i : Fin N, y i) ^ 2) / (N : ℝ) := by
      have h1 : ∀ j : Fin N, (y j - (∑ i : Fin N, y i) / (N : ℝ)) ^ 2 =
          (y j) ^ 2 - 2 * ((∑ i : Fin N, y i) / (N : ℝ)) * y j +
            ((∑ i : Fin N, y i) / (N : ℝ)) ^ 2 := fun j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNne]
      ring
    rw [hexp]
    field_simp [hNne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p Ce y1 y2 z1 z2
    have hcub : (y1 ^ 3 - z1 ^ 3) * (y1 - z1) =
        (y1 - z1) ^ 2 * ((y1 + z1 / 2) ^ 2 + (3 / 4) * z1 ^ 2) := by ring
    refine ⟨?_, hcub, ?_, ?_⟩
    · unfold coupledY1Rhs coupledZ1Rhs fhnRhs1 gammaElec errRhs1; ring
    · rw [hcub]
      positivity
    · unfold errRhs1 errRhs2
      field_simp [p.hc.ne']
      ring
  · intro p Ce α t0 t1 y1 y2 z1 z2 y1' y2' z1' z2' hCe hα ht0 ht hy1c hy2c hz1c hz2c hode
    let lam : ℝ := 2 * min (2 * Ce - p.c) (p.b / p.c)
    have hlam_pos : 0 < lam := by
      have h1 : 0 < 2 * Ce - p.c := by linarith
      have h2 : 0 < p.b / p.c := div_pos p.hb p.hc
      exact mul_pos two_pos (lt_min h1 h2)
    let V : ℝ → ℝ := fun t => Vunc p (y1 t - z1 t) (y2 t - z2 t)
    let V' : ℝ → ℝ := fun t =>
      ((y1 t - z1 t) / p.c) * (y1' t - z1' t) + p.c * (y2 t - z2 t) * (y2' t - z2' t)
    have hVcont : ContinuousOn V (Set.Icc t0 t1) := by
      unfold V Vunc
      exact continuousOn_const.mul ((((hy1c.sub hz1c).pow 2).div_const p.c).add
        (continuousOn_const.mul ((hy2c.sub hz2c).pow 2)))
    have hVderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt V (V' t) t := by
      intro t ht_mem
      obtain ⟨hy1d, hy2d, hz1d, hz2d, _⟩ := hode t ht_mem
      have hd1 := ((hy1d.sub hz1d).pow 2).div_const p.c
      have hd2 := ((hy2d.sub hz2d).pow 2).const_mul p.c
      have hall : HasDerivAt V _ t := (hd1.add hd2).const_mul (1 / 2)
      exact hall.congr_deriv (by
        dsimp only [V']
        simp only [Pi.sub_apply]
        push_cast
        field_simp [p.hc.ne'])
    have hVineq : ∀ t ∈ Set.Ioo t0 t1, t ^ (1 - α) * V' t ≤ -lam * V t := by
      intro t ht_mem
      obtain ⟨_, _, _, _, heq1, heq2, heq3, heq4⟩ := hode t ht_mem
      have hde1 : t ^ (1 - α) * (y1' t - z1' t) =
          errRhs1 p Ce (y1 t) (z1 t) (y2 t - z2 t) 0 := by
        have : t ^ (1 - α) * (y1' t - z1' t) = t ^ (1 - α) * y1' t - t ^ (1 - α) * z1' t := by ring
        rw [this, heq1, heq3]
        unfold coupledY1Rhs coupledZ1Rhs fhnRhs1 gammaElec errRhs1
        ring
      have hde2 : t ^ (1 - α) * (y2' t - z2' t) = errRhs2 p (y1 t - z1 t) (y2 t - z2 t) := by
        have : t ^ (1 - α) * (y2' t - z2' t) = t ^ (1 - α) * y2' t - t ^ (1 - α) * z2' t := by ring
        rw [this, heq2, heq4]
        unfold fhnRhs2 errRhs2
        ring
      have hlhs : t ^ (1 - α) * V' t =
          -((2 * Ce / p.c - 1) * (y1 t - z1 t) ^ 2 + p.b * (y2 t - z2 t) ^ 2 +
            ((y1 t - z1 t) ^ 2 / 3) * ((y1 t + z1 t / 2) ^ 2 + (3 / 4) * z1 t ^ 2)) := by
        dsimp only [V']
        calc t ^ (1 - α) * (((y1 t - z1 t) / p.c) * (y1' t - z1' t) +
                p.c * (y2 t - z2 t) * (y2' t - z2' t))
            = ((y1 t - z1 t) / p.c) * (t ^ (1 - α) * (y1' t - z1' t)) +
                p.c * (y2 t - z2 t) * (t ^ (1 - α) * (y2' t - z2' t)) := by ring
          _ = ((y1 t - z1 t) / p.c) * errRhs1 p Ce (y1 t) (z1 t) (y2 t - z2 t) 0 +
                p.c * (y2 t - z2 t) * errRhs2 p (y1 t - z1 t) (y2 t - z2 t) := by rw [hde1, hde2]
          _ = -((2 * Ce / p.c - 1) * (y1 t - z1 t) ^ 2 + p.b * (y2 t - z2 t) ^ 2 +
                ((y1 t - z1 t) ^ 2 / 3) * ((y1 t + z1 t / 2) ^ 2 + (3 / 4) * z1 t ^ 2)) := by
              unfold errRhs1 errRhs2
              field_simp [p.hc.ne']
              ring
      rw [hlhs]
      have hcub_nn : 0 ≤ ((y1 t - z1 t) ^ 2 / 3) * ((y1 t + z1 t / 2) ^ 2 + (3 / 4) * z1 t ^ 2) := by
        positivity
      have hm1 : lam / (2 * p.c) ≤ 2 * Ce / p.c - 1 := by
        have hmin : min (2 * Ce - p.c) (p.b / p.c) ≤ 2 * Ce - p.c := min_le_left _ _
        have : (2 * Ce - p.c) / p.c = 2 * Ce / p.c - 1 := by field_simp [p.hc.ne']
        dsimp only [lam]
        rw [← this]
        have : 2 * min (2 * Ce - p.c) (p.b / p.c) / (2 * p.c) =
            min (2 * Ce - p.c) (p.b / p.c) / p.c := by field_simp [p.hc.ne']
        rw [this]
        exact div_le_div_of_nonneg_right hmin p.hc.le
      have hm2 : lam * p.c / 2 ≤ p.b := by
        have hmin : min (2 * Ce - p.c) (p.b / p.c) ≤ p.b / p.c := min_le_right _ _
        dsimp only [lam]
        have hmul := mul_le_mul_of_nonneg_right hmin p.hc.le
        rw [div_mul_cancel₀ _ p.hc.ne'] at hmul
        linarith
      have hq : lam * V t ≤ (2 * Ce / p.c - 1) * (y1 t - z1 t) ^ 2 + p.b * (y2 t - z2 t) ^ 2 := by
        dsimp only [V]
        unfold Vunc
        have h1 : lam * ((1 / 2) * ((y1 t - z1 t) ^ 2 / p.c + p.c * (y2 t - z2 t) ^ 2)) =
            (lam / (2 * p.c)) * (y1 t - z1 t) ^ 2 + (lam * p.c / 2) * (y2 t - z2 t) ^ 2 := by
          field_simp [p.hc.ne']
        rw [h1]
        nlinarith [sq_nonneg (y1 t - z1 t), sq_nonneg (y2 t - z2 t)]
      linarith
    exact conf_gronwall_zero hα hlam_pos ht0 ht hVcont hVderiv hVineq
  · intro p Ce y1
    have hdet : Matrix.det (transverseJacobian p Ce y1) =
        (1 - p.b) + p.b * y1 ^ 2 + (2 * p.b / p.c) * Ce := by
      unfold transverseJacobian
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      field_simp [p.hc.ne']
      ring
    have hdet0 : Matrix.det (transverseJacobian p Ce 0) = (1 - p.b) + (2 * p.b / p.c) * Ce := by
      unfold transverseJacobian
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      field_simp [p.hc.ne']
      ring
    refine ⟨hdet, ?_, ?_⟩
    · rw [hdet0]
      have hpos : 0 < 2 * p.b / p.c := div_pos (mul_pos two_pos p.hb) p.hc
      constructor
      · intro h
        have h1 : (2 * p.b / p.c) * Ce < -(1 - p.b) := by linarith
        have h2 : Ce < -(1 - p.b) / (2 * p.b / p.c) := (lt_div_iff₀' hpos).mpr h1
        have heq : -(1 - p.b) / (2 * p.b / p.c) = -p.c * (1 - p.b) / (2 * p.b) := by
          field_simp [p.hb.ne', p.hc.ne']
        rwa [heq] at h2
      · intro h
        have heq : -p.c * (1 - p.b) / (2 * p.b) = -(1 - p.b) / (2 * p.b / p.c) := by
          field_simp [p.hb.ne', p.hc.ne']
        rw [heq, lt_div_iff₀' hpos] at h
        linarith
    · intro hneg
      let tr0 : ℝ := p.c - 2 * Ce - p.b / p.c
      let d0 : ℝ := Matrix.det (transverseJacobian p Ce 0)
      let disc : ℝ := tr0 ^ 2 - 4 * d0
      have hdisc_gt : tr0 ^ 2 < disc := by dsimp only [disc]; linarith
      have hdisc_pos : 0 < disc := lt_of_le_of_lt (sq_nonneg tr0) hdisc_gt
      let r : ℝ := (tr0 + Real.sqrt disc) / 2
      have hsqrt_gt : |tr0| < Real.sqrt disc := by
        rw [Real.lt_sqrt (abs_nonneg tr0), sq_abs]
        exact hdisc_gt
      have hr_pos : 0 < r := by
        have : -tr0 ≤ |tr0| := neg_le_abs tr0
        dsimp only [r]; linarith
      refine ⟨r, hr_pos, ?_⟩
      have hmap : (transverseJacobian p Ce 0).map (algebraMap ℝ ℂ) =
          !![((p.c * (1 - (0 : ℝ) ^ 2) - 2 * Ce : ℝ) : ℂ), ((-p.c : ℝ) : ℂ);
            ((1 / p.c : ℝ) : ℂ), ((-p.b / p.c : ℝ) : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [transverseJacobian]
      rw [hmap, char_det_fin2]
      have hr_root : r ^ 2 - tr0 * r + d0 = 0 := by
        dsimp only [r]
        have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
        nlinarith [hsq]
      have hreal : (r ^ 2 - tr0 * r + d0 : ℝ) =
          r ^ 2 + -(p.c * (1 - 0 ^ 2) - 2 * Ce + -p.b / p.c) * r +
            ((p.c * (1 - 0 ^ 2) - 2 * Ce) * (-p.b / p.c) - -p.c * (1 / p.c)) := by
        dsimp only [tr0, d0]
        rw [hdet0]
        field_simp [p.hc.ne']
        ring
      have h0 : ((r ^ 2 - tr0 * r + d0 : ℝ) : ℂ) = 0 := by rw [hr_root]; simp
      rw [← h0, hreal]
      push_cast
      ring
  · intro N hN y
    have hN1 : 1 ≤ N := by omega
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have heq1 : sigmaEq17Sq y = varPopN y / ((N : ℝ) - 1) := by
      unfold sigmaEq17Sq
      rw [hvar_id hN1 y]
    have heq2 : sigmaEq17Sq y = varSampleN y / (N : ℝ) := by
      rw [heq1]
      unfold varPopN varSampleN
      field_simp [hNpos.ne', hNm1.ne']
    refine ⟨heq1, heq2, ?_⟩
    intro hN3 hvpos
    have hNm1_gt1 : (1 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hlt1 : sigmaEq17Sq y < varPopN y := by
      rw [heq1]
      exact div_lt_self hvpos hNm1_gt1
    have hlt2 : varPopN y < varSampleN y := by
      unfold varPopN varSampleN
      have hsum_pos : 0 < ∑ j : Fin N, (y j - meanN y) ^ 2 := by
        unfold varPopN at hvpos
        exact (div_pos_iff_of_pos_right hNpos).mp hvpos
      exact div_lt_div_of_pos_left hsum_pos hNm1 (by linarith)
    have hsq_nn : 0 ≤ sigmaEq17Sq y := by
      rw [heq1]; exact div_nonneg hvpos.le hNm1.le
    exact ⟨Real.sqrt_lt_sqrt hsq_nn hlt1, Real.sqrt_lt_sqrt hvpos.le hlt2⟩
  · intro u v
    have hsq : sigmaEq17Sq ![u, v] = ((u - v) / 2) ^ 2 := by
      unfold sigmaEq17Sq
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hval : sigmaEq17 ![u, v] = |u - v| / 2 := by
      unfold sigmaEq17
      rw [hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine ⟨hval, ?_⟩
    rw [hval]
    constructor
    · intro h
      have : |u - v| = 0 := by linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    · intro h; rw [h, sub_self, abs_zero, zero_div]
  · refine ⟨?_, ?_, ?_⟩
    · unfold sigmaEq17Sq
      simp [Fin.sum_univ_three]
      norm_num
    · unfold varPopN meanN
      simp [Fin.sum_univ_three]
      norm_num
    · unfold varSampleN meanN
      simp [Fin.sum_univ_three]
      norm_num

/-! ### Theorem 6: Lyapunov Synchronization Controller Audit (Erratum 4) & Rigorous Strict Completion -/

/-- **Theorem 6 (Eqs. 21-23 Controller Audit, Erratum 4 & Strict Global Exponential Completion)**:
    1. Substituting verbatim Eq. (23) (`K_C^{Eq23}`) into Eq. (21) cancels `C_e`, `I_e`, `a`, and
       `y1^3 - z1^3` identically to yield the linear damped oscillator `T^alpha e1 = -e2/c`,
       `T^alpha e2 = (e1 - b e2)/c`, with Eq. (22) derivative `T^alpha V_L = -(b/c) e2^2 <= 0`.
    2. **Erratum 4 (Negative-Semidefinite Gap)**: `T^alpha V_L` vanishes identically on the entire
       nonzero `e1`-axis (`e1 != 0, e2 = 0`) where `V_L = e1^2 / 2 > 0`, refuting any strict
       exponential Lyapunov inequality `T^alpha V_L <= -lam V_L` (`lam > 0`) on `V_L` alone.
    3. **Unconditional Hurwitz Stability**: Every complex eigenvalue of `A_Eq23` has `Re(z) < 0`
       for all `b, c > 0`; at Sacu's `(b, c) = (4/5, 3)`, `Re(z) = -2/15` and `Im(z)^2 = 21/225`.
    4. **Rigorous Strict Completion via `Wstrict`**: The Lyapunov-equation quadratic form
       `W(e1, e2) = (c/(4b)) ((2 + b^2) e1^2 - 2 b e1 e2 + 2 e2^2)` satisfies
       `(c/(2b)) V_L <= W <= (c(2 + b + b^2)/(2b)) V_L` and exact strict dissipation
       `T^alpha W = -V_L <= -lambda_W W` (`lambda_W = 2b / (c(2 + b + b^2))`), proving global
       conformable exponential synchronization for verbatim Eq. (23) under both zero-anchored and
       `t0`-shifted clocks.
    5. **Strictly Damped Repair `KC_Repaired` (`k > 0`)**: Makes `V_L` itself a strict Lyapunov
       function `T^alpha V_L = -k e1^2 - (b/c) e2^2 <= -2 min(k, b/c) V_L`, yielding monotone
       Euclidean-norm exponential contraction with zero transient overshoot. -/
theorem solution_lyapunov_controller_audit_and_strict_completion :
    (∀ (p : FHNParams) (Ce y1 z1 e2 : ℝ),
      errRhs1 p Ce y1 z1 e2 (KC_Eq23 p Ce y1 z1 e2) = -e2 / p.c ∧
      (y1 - z1) * errRhs1 p Ce y1 z1 e2 (KC_Eq23 p Ce y1 z1 e2) +
        e2 * errRhs2 p (y1 - z1) e2 = -(p.b / p.c) * e2 ^ 2) ∧
    (∀ (p : FHNParams),
      (∀ e1 : ℝ, e1 ≠ 0 → 0 < VL e1 0 ∧ -(p.b / p.c) * (0 : ℝ) ^ 2 = 0) ∧
      ¬ ∃ lam : ℝ, 0 < lam ∧ ∀ e1 e2 : ℝ, -(p.b / p.c) * e2 ^ 2 ≤ -lam * VL e1 e2) ∧
    (∀ (p : FHNParams) (z : ℂ),
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (A_Eq23 p).map (algebraMap ℝ ℂ)) = 0 → z.re < 0) ∧
    (∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (A_Eq23 witnessFHN_firing).map (algebraMap ℝ ℂ)) = 0 →
      z.re = -(2 / 15) ∧ z.im ^ 2 = 21 / 225) ∧
    (∀ (p : FHNParams) (e1 e2 : ℝ),
      (p.c / (2 * p.b)) * VL e1 e2 ≤ Wstrict p e1 e2 ∧
      Wstrict p e1 e2 ≤ (p.c * (2 + p.b + p.b ^ 2) / (2 * p.b)) * VL e1 e2 ∧
      ((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 - p.b * e2)) * (-e2 / p.c) +
        ((p.c / (2 * p.b)) * (-p.b * e1 + 2 * e2)) * errRhs2 p e1 e2 = -VL e1 e2 ∧
      -VL e1 e2 ≤ -lambdaW p * Wstrict p e1 e2) ∧
    (∀ (p : FHNParams) (α t0 t1 : ℝ) (e1 e2 e1' e2' : ℝ → ℝ),
      0 < α → 0 < t0 → t0 ≤ t1 →
      ContinuousOn e1 (Set.Icc t0 t1) → ContinuousOn e2 (Set.Icc t0 t1) →
      (∀ t ∈ Set.Ioo t0 t1, HasDerivAt e1 (e1' t) t ∧ HasDerivAt e2 (e2' t) t ∧
        t ^ (1 - α) * e1' t = -e2 t / p.c ∧
        t ^ (1 - α) * e2' t = errRhs2 p (e1 t) (e2 t)) →
      Wstrict p (e1 t1) (e2 t1) ≤
        Wstrict p (e1 t0) (e2 t0) *
          Real.exp (-lambdaW p * (confClock α t1 - confClock α t0)) ∧
      e1 t1 ^ 2 + e2 t1 ^ 2 ≤
        (2 + p.b + p.b ^ 2) * (e1 t0 ^ 2 + e2 t0 ^ 2) *
          Real.exp (-lambdaW p * (confClock α t1 - confClock α t0))) ∧
    (∀ (p : FHNParams) (α t0 t1 : ℝ) (e1 e2 e1' e2' : ℝ → ℝ),
      0 < α → t0 ≤ t1 →
      ContinuousOn e1 (Set.Icc t0 t1) → ContinuousOn e2 (Set.Icc t0 t1) →
      (∀ t ∈ Set.Ioo t0 t1, HasDerivAt e1 (e1' t) t ∧ HasDerivAt e2 (e2' t) t ∧
        (t - t0) ^ (1 - α) * e1' t = -e2 t / p.c ∧
        (t - t0) ^ (1 - α) * e2' t = errRhs2 p (e1 t) (e2 t)) →
      e1 t1 ^ 2 + e2 t1 ^ 2 ≤
        (2 + p.b + p.b ^ 2) * (e1 t0 ^ 2 + e2 t0 ^ 2) *
          Real.exp (-lambdaW p * confClockShifted t0 α t1)) ∧
    (∀ (p : FHNParams) (Ce k α t0 t1 : ℝ) (e1 e2 e1' e2' : ℝ → ℝ),
      0 < k → 0 < α → 0 < t0 → t0 ≤ t1 →
      (∀ y1 z1 w : ℝ, errRhs1 p Ce y1 z1 w (KC_Repaired p Ce k y1 z1 w) =
        -k * (y1 - z1) - w / p.c) →
      ContinuousOn e1 (Set.Icc t0 t1) → ContinuousOn e2 (Set.Icc t0 t1) →
      (∀ t ∈ Set.Ioo t0 t1, HasDerivAt e1 (e1' t) t ∧ HasDerivAt e2 (e2' t) t ∧
        t ^ (1 - α) * e1' t = -k * e1 t - e2 t / p.c ∧
        t ^ (1 - α) * e2' t = errRhs2 p (e1 t) (e2 t)) →
      e1 t1 ^ 2 + e2 t1 ^ 2 ≤
        (e1 t0 ^ 2 + e2 t0 ^ 2) *
          Real.exp (-(2 * min k (p.b / p.c)) * (confClock α t1 - confClock α t0))) := by
  have hW_bounds : ∀ (p : FHNParams) (e1 e2 : ℝ),
      (p.c / (2 * p.b)) * VL e1 e2 ≤ Wstrict p e1 e2 ∧
      Wstrict p e1 e2 ≤ (p.c * (2 + p.b + p.b ^ 2) / (2 * p.b)) * VL e1 e2 ∧
      ((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 - p.b * e2)) * (-e2 / p.c) +
        ((p.c / (2 * p.b)) * (-p.b * e1 + 2 * e2)) * errRhs2 p e1 e2 = -VL e1 e2 ∧
      -VL e1 e2 ≤ -lambdaW p * Wstrict p e1 e2 := by
    intro p e1 e2
    have hfac : 0 < p.c / (4 * p.b) := div_pos p.hc (mul_pos (by norm_num) p.hb)
    have hlow : (p.c / (2 * p.b)) * VL e1 e2 ≤ Wstrict p e1 e2 := by
      have hdiff : Wstrict p e1 e2 - (p.c / (2 * p.b)) * VL e1 e2 =
          (p.c / (4 * p.b)) * ((p.b * e1 - e2) ^ 2 + e1 ^ 2) := by
        unfold Wstrict VL; ring
      have hnn : 0 ≤ (p.c / (4 * p.b)) * ((p.b * e1 - e2) ^ 2 + e1 ^ 2) := by positivity
      linarith
    have hhi : Wstrict p e1 e2 ≤ (p.c * (2 + p.b + p.b ^ 2) / (2 * p.b)) * VL e1 e2 := by
      have hdiff : (p.c * (2 + p.b + p.b ^ 2) / (2 * p.b)) * VL e1 e2 - Wstrict p e1 e2 =
          (p.c / (4 * p.b)) * (p.b * (e1 + e2) ^ 2 + p.b ^ 2 * e2 ^ 2) := by
        unfold Wstrict VL; ring
      have hnn : 0 ≤ (p.c / (4 * p.b)) * (p.b * (e1 + e2) ^ 2 + p.b ^ 2 * e2 ^ 2) := by
        have hb := p.hb
        positivity
      linarith
    have hdiss : ((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 - p.b * e2)) * (-e2 / p.c) +
        ((p.c / (2 * p.b)) * (-p.b * e1 + 2 * e2)) * errRhs2 p e1 e2 = -VL e1 e2 := by
      unfold errRhs2 VL
      field_simp [p.hb.ne', p.hc.ne']
      ring
    have hrate : -VL e1 e2 ≤ -lambdaW p * Wstrict p e1 e2 := by
      have hpos_d : 0 < 2 + p.b + p.b ^ 2 := by nlinarith [p.hb, sq_nonneg p.b]
      have hlam_pos : 0 < lambdaW p := by
        unfold lambdaW
        exact div_pos (mul_pos two_pos p.hb) (mul_pos p.hc hpos_d)
      have hmul := mul_le_mul_of_nonneg_left hhi hlam_pos.le
      have hprod : lambdaW p * (p.c * (2 + p.b + p.b ^ 2) / (2 * p.b)) = 1 := by
        unfold lambdaW
        field_simp [p.hb.ne', p.hc.ne', hpos_d.ne']
      rw [← mul_assoc, hprod, one_mul] at hmul
      linarith
    exact ⟨hlow, hhi, hdiss, hrate⟩
  have hlamW_pos : ∀ p : FHNParams, 0 < lambdaW p := by
    intro p
    unfold lambdaW
    have hpos_d : 0 < 2 + p.b + p.b ^ 2 := by nlinarith [p.hb, sq_nonneg p.b]
    exact div_pos (mul_pos two_pos p.hb) (mul_pos p.hc hpos_d)
  refine ⟨?_, ?_, ?_, ?_, hW_bounds, ?_, ?_, ?_⟩
  · intro p Ce y1 z1 e2
    have h1 : errRhs1 p Ce y1 z1 e2 (KC_Eq23 p Ce y1 z1 e2) = -e2 / p.c := by
      unfold errRhs1 KC_Eq23; ring
    refine ⟨h1, ?_⟩
    rw [h1]
    unfold errRhs2
    field_simp [p.hc.ne']
    ring
  · intro p
    refine ⟨?_, ?_⟩
    · intro e1 he1
      unfold VL
      refine ⟨by positivity, by ring⟩
    · rintro ⟨lam, hlam, hall⟩
      have h1 := hall 1 0
      unfold VL at h1
      norm_num at h1
      linarith
  · intro p z hdet
    have hmap : (A_Eq23 p).map (algebraMap ℝ ℂ) =
        !![(0 : ℂ), ((-1 / p.c : ℝ) : ℂ); ((1 / p.c : ℝ) : ℂ), ((-p.b / p.c : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A_Eq23]
    rw [hmap, char_det_fin2] at hdet
    have hquad : z ^ 2 + ((p.b / p.c : ℝ) : ℂ) * z + ((1 / p.c ^ 2 : ℝ) : ℂ) = 0 := by
      convert hdet using 1
      push_cast
      ring
    exact complex_quadratic_hurwitz (div_pos p.hb p.hc) (div_pos one_pos (sq_pos_of_pos p.hc)) hquad
  · intro z hdet
    have hmap : (A_Eq23 witnessFHN_firing).map (algebraMap ℝ ℂ) =
        !![(0 : ℂ), ((-(1 / 3) : ℝ) : ℂ); ((1 / 3 : ℝ) : ℂ), ((-(4 / 15) : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A_Eq23, witnessFHN_firing] <;> norm_num
    rw [hmap, char_det_fin2] at hdet
    have hquad : z ^ 2 + ((4 / 15 : ℝ) : ℂ) * z + ((1 / 9 : ℝ) : ℂ) = 0 := by
      convert hdet using 1
      push_cast
      ring
    have hre : z.re ^ 2 - z.im ^ 2 + (4 / 15) * z.re + (1 / 9) = 0 := by
      have := congr_arg Complex.re hquad
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, sq] at this
      linarith
    have him : z.im * (2 * z.re + 4 / 15) = 0 := by
      have := congr_arg Complex.im hquad
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, sq] at this
      linarith
    rcases mul_eq_zero.mp him with hy | h2x
    · exfalso
      rw [hy] at hre
      nlinarith [sq_nonneg (z.re + 2 / 15)]
    · have hzx : z.re = -(2 / 15) := by linarith
      refine ⟨hzx, ?_⟩
      rw [hzx] at hre
      linarith
  · intro p α t0 t1 e1 e2 e1' e2' hα ht0 ht he1c he2c hode
    let W : ℝ → ℝ := fun t => Wstrict p (e1 t) (e2 t)
    let W' : ℝ → ℝ := fun t =>
      ((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 t - p.b * e2 t)) * e1' t +
      ((p.c / (2 * p.b)) * (-p.b * e1 t + 2 * e2 t)) * e2' t
    have hWcont : ContinuousOn W (Set.Icc t0 t1) := by
      unfold W Wstrict
      exact continuousOn_const.mul (((continuousOn_const.mul (he1c.pow 2)).sub
        ((continuousOn_const.mul he1c).mul he2c)).add (continuousOn_const.mul (he2c.pow 2)))
    have hWderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt W (W' t) t := by
      intro t ht_mem
      obtain ⟨hd1, hd2, _⟩ := hode t ht_mem
      have h1 := (hd1.pow 2).const_mul (2 + p.b ^ 2)
      have h2 := (hd1.const_mul (2 * p.b)).mul hd2
      have h3 := (hd2.pow 2).const_mul 2
      have hall : HasDerivAt W _ t := ((h1.sub h2).add h3).const_mul (p.c / (4 * p.b))
      exact hall.congr_deriv (by dsimp only [W']; push_cast; ring)
    have hWineq : ∀ t ∈ Set.Ioo t0 t1, t ^ (1 - α) * W' t ≤ -lambdaW p * W t := by
      intro t ht_mem
      obtain ⟨_, _, heq1, heq2⟩ := hode t ht_mem
      obtain ⟨_, _, hdiss, hrate⟩ := hW_bounds p (e1 t) (e2 t)
      have hrewrite : t ^ (1 - α) * W' t = -VL (e1 t) (e2 t) := by
        dsimp only [W']
        calc t ^ (1 - α) *
              (((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 t - p.b * e2 t)) * e1' t +
               ((p.c / (2 * p.b)) * (-p.b * e1 t + 2 * e2 t)) * e2' t)
            = ((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 t - p.b * e2 t)) * (t ^ (1 - α) * e1' t) +
              ((p.c / (2 * p.b)) * (-p.b * e1 t + 2 * e2 t)) * (t ^ (1 - α) * e2' t) := by ring
          _ = -VL (e1 t) (e2 t) := by rw [heq1, heq2, hdiss]
      rw [hrewrite]
      exact hrate
    have hdecay := conf_gronwall_zero hα (hlamW_pos p) ht0 ht hWcont hWderiv hWineq
    refine ⟨hdecay, ?_⟩
    obtain ⟨hlow1, _, _, _⟩ := hW_bounds p (e1 t1) (e2 t1)
    obtain ⟨_, hhi0, _, _⟩ := hW_bounds p (e1 t0) (e2 t0)
    have hfac : 0 < p.c / (4 * p.b) := div_pos p.hc (mul_pos (by norm_num) p.hb)
    have h1 : (p.c / (2 * p.b)) * VL (e1 t1) (e2 t1) ≤
        ((p.c * (2 + p.b + p.b ^ 2) / (2 * p.b)) * VL (e1 t0) (e2 t0)) *
          Real.exp (-lambdaW p * (confClock α t1 - confClock α t0)) :=
      le_trans hlow1 (le_trans hdecay (mul_le_mul_of_nonneg_right hhi0 (Real.exp_pos _).le))
    have h2 : (p.c / (4 * p.b)) * (e1 t1 ^ 2 + e2 t1 ^ 2) ≤
        (p.c / (4 * p.b)) * ((2 + p.b + p.b ^ 2) * (e1 t0 ^ 2 + e2 t0 ^ 2) *
          Real.exp (-lambdaW p * (confClock α t1 - confClock α t0))) := by
      unfold VL at h1
      convert h1 using 1 <;> ring
    exact le_of_mul_le_mul_left h2 hfac
  · intro p α t0 t1 e1 e2 e1' e2' hα ht he1c he2c hode
    let W : ℝ → ℝ := fun t => Wstrict p (e1 t) (e2 t)
    let W' : ℝ → ℝ := fun t =>
      ((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 t - p.b * e2 t)) * e1' t +
      ((p.c / (2 * p.b)) * (-p.b * e1 t + 2 * e2 t)) * e2' t
    have hWcont : ContinuousOn W (Set.Icc t0 t1) := by
      unfold W Wstrict
      exact continuousOn_const.mul (((continuousOn_const.mul (he1c.pow 2)).sub
        ((continuousOn_const.mul he1c).mul he2c)).add (continuousOn_const.mul (he2c.pow 2)))
    have hWderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt W (W' t) t := by
      intro t ht_mem
      obtain ⟨hd1, hd2, _⟩ := hode t ht_mem
      have h1 := (hd1.pow 2).const_mul (2 + p.b ^ 2)
      have h2 := (hd1.const_mul (2 * p.b)).mul hd2
      have h3 := (hd2.pow 2).const_mul 2
      have hall : HasDerivAt W _ t := ((h1.sub h2).add h3).const_mul (p.c / (4 * p.b))
      exact hall.congr_deriv (by dsimp only [W']; push_cast; ring)
    have hWineq : ∀ t ∈ Set.Ioo t0 t1, (t - t0) ^ (1 - α) * W' t ≤ -lambdaW p * W t := by
      intro t ht_mem
      obtain ⟨_, _, heq1, heq2⟩ := hode t ht_mem
      obtain ⟨_, _, hdiss, hrate⟩ := hW_bounds p (e1 t) (e2 t)
      have hrewrite : (t - t0) ^ (1 - α) * W' t = -VL (e1 t) (e2 t) := by
        dsimp only [W']
        calc (t - t0) ^ (1 - α) *
              (((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 t - p.b * e2 t)) * e1' t +
               ((p.c / (2 * p.b)) * (-p.b * e1 t + 2 * e2 t)) * e2' t)
            = ((p.c / (2 * p.b)) * ((2 + p.b ^ 2) * e1 t - p.b * e2 t)) *
                ((t - t0) ^ (1 - α) * e1' t) +
              ((p.c / (2 * p.b)) * (-p.b * e1 t + 2 * e2 t)) *
                ((t - t0) ^ (1 - α) * e2' t) := by ring
          _ = -VL (e1 t) (e2 t) := by rw [heq1, heq2, hdiss]
      rw [hrewrite]
      exact hrate
    have hdecay := conf_gronwall_shifted hα (hlamW_pos p) ht hWcont hWderiv hWineq
    obtain ⟨hlow1, _, _, _⟩ := hW_bounds p (e1 t1) (e2 t1)
    obtain ⟨_, hhi0, _, _⟩ := hW_bounds p (e1 t0) (e2 t0)
    have hfac : 0 < p.c / (4 * p.b) := div_pos p.hc (mul_pos (by norm_num) p.hb)
    have h1 : (p.c / (2 * p.b)) * VL (e1 t1) (e2 t1) ≤
        ((p.c * (2 + p.b + p.b ^ 2) / (2 * p.b)) * VL (e1 t0) (e2 t0)) *
          Real.exp (-lambdaW p * confClockShifted t0 α t1) :=
      le_trans hlow1 (le_trans hdecay (mul_le_mul_of_nonneg_right hhi0 (Real.exp_pos _).le))
    have h2 : (p.c / (4 * p.b)) * (e1 t1 ^ 2 + e2 t1 ^ 2) ≤
        (p.c / (4 * p.b)) * ((2 + p.b + p.b ^ 2) * (e1 t0 ^ 2 + e2 t0 ^ 2) *
          Real.exp (-lambdaW p * confClockShifted t0 α t1)) := by
      unfold VL at h1
      convert h1 using 1 <;> ring
    exact le_of_mul_le_mul_left h2 hfac
  · intro p Ce k α t0 t1 e1 e2 e1' e2' hk hα ht0 ht _ he1c he2c hode
    let lam : ℝ := 2 * min k (p.b / p.c)
    have hlam_pos : 0 < lam := mul_pos two_pos (lt_min hk (div_pos p.hb p.hc))
    let V : ℝ → ℝ := fun t => VL (e1 t) (e2 t)
    let V' : ℝ → ℝ := fun t => e1 t * e1' t + e2 t * e2' t
    have hVcont : ContinuousOn V (Set.Icc t0 t1) := by
      unfold V VL
      exact ((he1c.pow 2).add (he2c.pow 2)).div_const 2
    have hVderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt V (V' t) t := by
      intro t ht_mem
      obtain ⟨hd1, hd2, _⟩ := hode t ht_mem
      have hall : HasDerivAt V _ t := ((hd1.pow 2).add (hd2.pow 2)).div_const 2
      convert hall using 1
      dsimp only [V']; push_cast; ring
    have hVineq : ∀ t ∈ Set.Ioo t0 t1, t ^ (1 - α) * V' t ≤ -lam * V t := by
      intro t ht_mem
      obtain ⟨_, _, heq1, heq2⟩ := hode t ht_mem
      have hlhs : t ^ (1 - α) * V' t = -(k * e1 t ^ 2 + (p.b / p.c) * e2 t ^ 2) := by
        dsimp only [V']
        calc t ^ (1 - α) * (e1 t * e1' t + e2 t * e2' t)
            = e1 t * (t ^ (1 - α) * e1' t) + e2 t * (t ^ (1 - α) * e2' t) := by ring
          _ = e1 t * (-k * e1 t - e2 t / p.c) + e2 t * errRhs2 p (e1 t) (e2 t) := by
              rw [heq1, heq2]
          _ = -(k * e1 t ^ 2 + (p.b / p.c) * e2 t ^ 2) := by
              unfold errRhs2; field_simp [p.hc.ne']; ring
      rw [hlhs]
      have hm1 : lam / 2 ≤ k := by dsimp only [lam]; linarith [min_le_left k (p.b / p.c)]
      have hm2 : lam / 2 ≤ p.b / p.c := by dsimp only [lam]; linarith [min_le_right k (p.b / p.c)]
      dsimp only [V]; unfold VL
      nlinarith [sq_nonneg (e1 t), sq_nonneg (e2 t)]
    have hdecay := conf_gronwall_zero hα hlam_pos ht0 ht hVcont hVderiv hVineq
    dsimp only [V] at hdecay
    unfold VL at hdecay
    linarith

/-! ### Theorem 7: Global Dissipativity, Absorbing Ellipsoid & Fractional Sync Crossover Time -/

/-- **Theorem 7 (Global Absorbing Ellipsoid & Fractional-Order Sync Crossover Time)**:
    1. Exact SOS global dissipation identity:
       `(y1/c) f1 + c y2 f2 = -(b/c) E_FHN + R - (1/3)(y1^2 - (3/2) K)^2 - (1/2)(y1 - I_e)^2 - (b/2)(y2 - a/b)^2`,
       and passive electrical coupling (`C_e >= 0`, Eq. 16) adds `-(C_e / c)(y1 - z1)^2 <= 0`.
    2. **Global Absorbing Ellipsoid**: Every `C^1` solution of the conformable FHN ODE satisfies
       `E_FHN(t1) <= R/mu + (E_FHN(t0) - R/mu) exp(-mu (s(t1) - s(t0))) <= max(E_FHN(t0), R/mu)`
       (`R/mu = 9829/1152` at benchmark parameters, excluding finite-time blow-up for all `I_e, alpha`).
    3. **Exact Fractional-Order Synchronization Crossover**: For `0 < alpha1 < alpha2 <= 1`, the
       true conformal clocks `t^alpha1 / alpha1` and `t^alpha2 / alpha2` intersect uniquely at
       `t_* = (alpha2 / alpha1)^(1 / (alpha2 - alpha1))` satisfying `exp(1/alpha2) < t_* < exp(1/alpha1)`.
       Smaller `alpha` accelerates exponential sync on `(0, t_*)` yet *slows* it on `(t_*, infty)`;
       for Fig. 7's `alpha1 = 3/4, alpha2 = 19/20`, `t_* < 4 < 100`, reversing sync order at `t = 100`. -/
theorem solution_global_dissipativity_absorbing_set_and_fractional_sync_rate :
    (∀ (p : FHNParams) (y1 y2 : ℝ),
      (y1 / p.c) * fhnRhs1 p y1 y2 + p.c * y2 * fhnRhs2 p y1 y2 =
        -fhnDissipRate p * fhnEnergy p y1 y2 + fhnAbsorbConst p -
        (1 / 3) * (y1 ^ 2 - (3 / 2) * (3 / 2 + p.b / (2 * p.c ^ 2))) ^ 2 -
        (1 / 2) * (y1 - p.Ie) ^ 2 -
        (p.b / 2) * (y2 - p.a / p.b) ^ 2 ∧
      (y1 / p.c) * fhnRhs1 p y1 y2 + p.c * y2 * fhnRhs2 p y1 y2 ≤
        -fhnDissipRate p * fhnEnergy p y1 y2 + fhnAbsorbConst p) ∧
    (∀ (p : FHNParams) (Ce y1 y2 z1 z2 : ℝ), 0 ≤ Ce →
      (y1 / p.c) * coupledY1Rhs p Ce y1 y2 z1 + p.c * y2 * fhnRhs2 p y1 y2 +
      (z1 / p.c) * coupledZ1Rhs p Ce y1 z1 z2 0 + p.c * z2 * fhnRhs2 p z1 z2 ≤
        -fhnDissipRate p * (fhnEnergy p y1 y2 + fhnEnergy p z1 z2) + 2 * fhnAbsorbConst p) ∧
    (∀ (p : FHNParams) (α t0 t1 : ℝ) (y1 y2 y1' y2' : ℝ → ℝ),
      0 < α → 0 < t0 → t0 ≤ t1 →
      ContinuousOn y1 (Set.Icc t0 t1) → ContinuousOn y2 (Set.Icc t0 t1) →
      (∀ t ∈ Set.Ioo t0 t1, HasDerivAt y1 (y1' t) t ∧ HasDerivAt y2 (y2' t) t ∧
        t ^ (1 - α) * y1' t = fhnRhs1 p (y1 t) (y2 t) ∧
        t ^ (1 - α) * y2' t = fhnRhs2 p (y1 t) (y2 t)) →
      fhnEnergy p (y1 t1) (y2 t1) ≤
        fhnAbsorbConst p / fhnDissipRate p +
          (fhnEnergy p (y1 t0) (y2 t0) - fhnAbsorbConst p / fhnDissipRate p) *
            Real.exp (-fhnDissipRate p * (confClock α t1 - confClock α t0)) ∧
      fhnEnergy p (y1 t1) (y2 t1) ≤
        max (fhnEnergy p (y1 t0) (y2 t0)) (fhnAbsorbConst p / fhnDissipRate p)) ∧
    (∀ (α1 α2 : ℝ), 0 < α1 → α1 < α2 →
      let tStar := syncCrossoverTime α1 α2
      confClock α1 tStar = confClock α2 tStar ∧
      Real.exp (1 / α2) < tStar ∧
      tStar < Real.exp (1 / α1) ∧
      (∀ (t lam : ℝ), 0 < t → t < tStar → 0 < lam →
        confClock α2 t < confClock α1 t ∧
        Real.exp (-lam * confClock α1 t) < Real.exp (-lam * confClock α2 t)) ∧
      (∀ (t lam : ℝ), tStar < t → 0 < lam →
        confClock α1 t < confClock α2 t ∧
        Real.exp (-lam * confClock α2 t) < Real.exp (-lam * confClock α1 t))) ∧
    (syncCrossoverTime (3 / 4) (19 / 20) < 4 ∧
      confClock (3 / 4) 100 < confClock (19 / 20) 100) := by
  have hsos : ∀ (p : FHNParams) (y1 y2 : ℝ),
      (y1 / p.c) * fhnRhs1 p y1 y2 + p.c * y2 * fhnRhs2 p y1 y2 =
        -fhnDissipRate p * fhnEnergy p y1 y2 + fhnAbsorbConst p -
        (1 / 3) * (y1 ^ 2 - (3 / 2) * (3 / 2 + p.b / (2 * p.c ^ 2))) ^ 2 -
        (1 / 2) * (y1 - p.Ie) ^ 2 -
        (p.b / 2) * (y2 - p.a / p.b) ^ 2 := by
    intro p y1 y2
    unfold fhnRhs1 fhnRhs2 fhnDissipRate fhnEnergy fhnAbsorbConst
    field_simp [p.hb.ne', p.hc.ne']
    ring
  have hdiss_le : ∀ (p : FHNParams) (y1 y2 : ℝ),
      (y1 / p.c) * fhnRhs1 p y1 y2 + p.c * y2 * fhnRhs2 p y1 y2 ≤
        -fhnDissipRate p * fhnEnergy p y1 y2 + fhnAbsorbConst p := by
    intro p y1 y2
    rw [hsos p y1 y2]
    have h1 : 0 ≤ (1 / 3) * (y1 ^ 2 - (3 / 2) * (3 / 2 + p.b / (2 * p.c ^ 2))) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2) * (y1 - p.Ie) ^ 2 := by positivity
    have h3 : 0 ≤ (p.b / 2) * (y2 - p.a / p.b) ^ 2 := by
      have hb := p.hb; positivity
    linarith
  have hcross : ∀ (α1 α2 : ℝ), 0 < α1 → α1 < α2 →
      let tStar := syncCrossoverTime α1 α2
      confClock α1 tStar = confClock α2 tStar ∧
      Real.exp (1 / α2) < tStar ∧
      tStar < Real.exp (1 / α1) ∧
      (∀ (t lam : ℝ), 0 < t → t < tStar → 0 < lam →
        confClock α2 t < confClock α1 t ∧
        Real.exp (-lam * confClock α1 t) < Real.exp (-lam * confClock α2 t)) ∧
      (∀ (t lam : ℝ), tStar < t → 0 < lam →
        confClock α1 t < confClock α2 t ∧
        Real.exp (-lam * confClock α2 t) < Real.exp (-lam * confClock α1 t)) := by
    intro α1 α2 hα1 hlt
    have hα2 : 0 < α2 := lt_trans hα1 hlt
    have hdiff : 0 < α2 - α1 := sub_pos.mpr hlt
    have hrat_gt1 : 1 < α2 / α1 := (one_lt_div hα1).mpr hlt
    have hrat_pos : 0 < α2 / α1 := by linarith
    let tStar := syncCrossoverTime α1 α2
    have htStar_pos : 0 < tStar := Real.rpow_pos_of_pos hrat_pos _
    have htStar_pow : tStar ^ (α2 - α1) = α2 / α1 := by
      dsimp only [tStar]; unfold syncCrossoverTime
      rw [← Real.rpow_mul hrat_pos.le, one_div_mul_cancel hdiff.ne', Real.rpow_one]
    have hlog_tStar : Real.log tStar = Real.log (α2 / α1) / (α2 - α1) := by
      dsimp only [tStar]; unfold syncCrossoverTime
      rw [Real.log_rpow hrat_pos]
      ring
    have hlog_lo : 1 / α2 < Real.log tStar := by
      rw [hlog_tStar, lt_div_iff₀ hdiff]
      have hinv : α1 / α2 < 1 := (div_lt_one hα2).mpr hlt
      have hlog_inv : Real.log (α1 / α2) < α1 / α2 - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hα1 hα2) hinv.ne
      have hneg : -Real.log (α1 / α2) = Real.log (α2 / α1) := by
        rw [← Real.log_inv, inv_div]
      have hgt : 1 - α1 / α2 < Real.log (α2 / α1) := by linarith
      have hident : (1 / α2) * (α2 - α1) = 1 - α1 / α2 := by field_simp [hα2.ne']
      linarith
    have hlog_hi : Real.log tStar < 1 / α1 := by
      rw [hlog_tStar, div_lt_iff₀ hdiff]
      have hlog_ub : Real.log (α2 / α1) < α2 / α1 - 1 :=
        Real.log_lt_sub_one_of_pos hrat_pos hrat_gt1.ne'
      have hident : (1 / α1) * (α2 - α1) = α2 / α1 - 1 := by field_simp [hα1.ne']
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold confClock
      have hpow2 : tStar ^ α2 = tStar ^ α1 * tStar ^ (α2 - α1) := by
        rw [← Real.rpow_add htStar_pos]
        congr 1; ring
      rw [hpow2, htStar_pow]
      field_simp [hα1.ne', hα2.ne']
      rfl
    · have := Real.exp_lt_exp.mpr hlog_lo
      rwa [Real.exp_log htStar_pos] at this
    · have := Real.exp_lt_exp.mpr hlog_hi
      rwa [Real.exp_log htStar_pos] at this
    · intro t lam ht htlt hlam
      have hpow_lt : t ^ (α2 - α1) < α2 / α1 := by
        rw [← htStar_pow]
        exact Real.rpow_lt_rpow ht.le htlt hdiff
      have hclk_lt : confClock α2 t < confClock α1 t := by
        unfold confClock
        have hpow2 : t ^ α2 = t ^ α1 * t ^ (α2 - α1) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        rw [hpow2, div_lt_div_iff₀ hα2 hα1]
        have h1 : t ^ (α2 - α1) * α1 < α2 := (lt_div_iff₀ hα1).mp hpow_lt
        have ht1 : 0 < t ^ α1 := Real.rpow_pos_of_pos ht _
        nlinarith
      exact ⟨hclk_lt, Real.exp_lt_exp.mpr (by nlinarith)⟩
    · intro t lam htgt hlam
      have ht : 0 < t := lt_trans htStar_pos htgt
      have hpow_gt : α2 / α1 < t ^ (α2 - α1) := by
        rw [← htStar_pow]
        exact Real.rpow_lt_rpow htStar_pos.le htgt hdiff
      have hclk_lt : confClock α1 t < confClock α2 t := by
        unfold confClock
        have hpow2 : t ^ α2 = t ^ α1 * t ^ (α2 - α1) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        rw [hpow2, div_lt_div_iff₀ hα1 hα2]
        have h1 : α2 < t ^ (α2 - α1) * α1 := (div_lt_iff₀ hα1).mp hpow_gt
        have ht1 : 0 < t ^ α1 := Real.rpow_pos_of_pos ht _
        nlinarith
      exact ⟨hclk_lt, Real.exp_lt_exp.mpr (by nlinarith)⟩
  refine ⟨fun p y1 y2 => ⟨hsos p y1 y2, hdiss_le p y1 y2⟩, ?_, ?_, hcross, ?_⟩
  · intro p Ce y1 y2 z1 z2 hCe
    have hc_eq :
        (y1 / p.c) * coupledY1Rhs p Ce y1 y2 z1 + p.c * y2 * fhnRhs2 p y1 y2 +
        (z1 / p.c) * coupledZ1Rhs p Ce y1 z1 z2 0 + p.c * z2 * fhnRhs2 p z1 z2 =
          ((y1 / p.c) * fhnRhs1 p y1 y2 + p.c * y2 * fhnRhs2 p y1 y2) +
          ((z1 / p.c) * fhnRhs1 p z1 z2 + p.c * z2 * fhnRhs2 p z1 z2) -
          (Ce / p.c) * (y1 - z1) ^ 2 := by
      unfold coupledY1Rhs coupledZ1Rhs gammaElec
      field_simp [p.hc.ne']
      ring
    rw [hc_eq]
    have h1 := hdiss_le p y1 y2
    have h2 := hdiss_le p z1 z2
    have h3 : 0 ≤ (Ce / p.c) * (y1 - z1) ^ 2 := by
      have hc := p.hc; positivity
    linarith
  · intro p α t0 t1 y1 y2 y1' y2' hα ht0 ht hy1c hy2c hode
    have hmu : 0 < fhnDissipRate p := div_pos p.hb p.hc
    let E : ℝ → ℝ := fun t => fhnEnergy p (y1 t) (y2 t)
    let E' : ℝ → ℝ := fun t => (y1 t / p.c) * y1' t + p.c * y2 t * y2' t
    have hEcont : ContinuousOn E (Set.Icc t0 t1) := by
      unfold E fhnEnergy
      exact continuousOn_const.mul (((hy1c.pow 2).div_const p.c).add
        (continuousOn_const.mul (hy2c.pow 2)))
    have hEderiv : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt E (E' t) t := by
      intro t ht_mem
      obtain ⟨hd1, hd2, _⟩ := hode t ht_mem
      have hall : HasDerivAt E _ t :=
        (((hd1.pow 2).div_const p.c).add ((hd2.pow 2).const_mul p.c)).const_mul (1 / 2)
      exact hall.congr_deriv (by dsimp only [E']; push_cast; field_simp [p.hc.ne'])
    have hEineq : ∀ t ∈ Set.Ioo t0 t1,
        t ^ (1 - α) * E' t ≤ -fhnDissipRate p * E t + fhnAbsorbConst p := by
      intro t ht_mem
      obtain ⟨_, _, heq1, heq2⟩ := hode t ht_mem
      have hrew : t ^ (1 - α) * E' t =
          (y1 t / p.c) * fhnRhs1 p (y1 t) (y2 t) + p.c * y2 t * fhnRhs2 p (y1 t) (y2 t) := by
        dsimp only [E']
        calc t ^ (1 - α) * ((y1 t / p.c) * y1' t + p.c * y2 t * y2' t)
            = (y1 t / p.c) * (t ^ (1 - α) * y1' t) + p.c * y2 t * (t ^ (1 - α) * y2' t) := by ring
          _ = _ := by rw [heq1, heq2]
      rw [hrew]
      exact hdiss_le p (y1 t) (y2 t)
    have hgr := conf_gronwall_zero_affine hα hmu ht0 ht hEcont hEderiv hEineq
    refine ⟨hgr, ?_⟩
    have hclk_le : confClock α t0 ≤ confClock α t1 := by
      unfold confClock
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht0.le ht hα.le) hα.le
    have hexp_le1 : Real.exp (-fhnDissipRate p * (confClock α t1 - confClock α t0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hexp_pos : 0 < Real.exp (-fhnDissipRate p * (confClock α t1 - confClock α t0)) :=
      Real.exp_pos _
    set M := max (E t0) (fhnAbsorbConst p / fhnDissipRate p)
    have h1 : E t0 ≤ M := le_max_left _ _
    have h2 : fhnAbsorbConst p / fhnDissipRate p ≤ M := le_max_right _ _
    nlinarith
  · have htStar_lt4 : syncCrossoverTime (3 / 4) (19 / 20) < 4 := by
      unfold syncCrossoverTime
      have hexp : (1 : ℝ) / (19 / 20 - 3 / 4) = 5 := by norm_num
      have hrat : ((19 : ℝ) / 20) / (3 / 4) = 19 / 15 := by norm_num
      rw [hexp, hrat]
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    obtain ⟨_, _, _, _, hlate⟩ := hcross (3 / 4) (19 / 20) (by norm_num) (by norm_num)
    exact ⟨htStar_lt4, (hlate 100 1 (by linarith) one_pos).1⟩

end

end BioProblems.ConformableFHNNeuronSync
