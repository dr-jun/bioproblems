import BioProblems.Statements.JansenRitHomeostaticPlasticity
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for the Multi-Frequency Jansen-Rit Neural Mass Model with Homeostatic ISP

Proves all sigmoid, PSP kernel, multi-frequency DC gain invariance, published errata audits,
homeostatic equilibrium affine law, and 7x7 Jacobian cancellation theorems for
Coronel-Oliveros et al. (2026), *PLOS Computational Biology* (PMC13183287).
-/

namespace BioProblems.JansenRitHomeostaticPlasticity

/-- Solution 1a: Strict bounds 0 < S(v) < zmax for all v in R. -/
theorem solution_sigmoid_bounds {zmax r vth : ℝ} (hz : 0 < zmax) (v : ℝ) :
    0 < sigmoid zmax r vth v ∧ sigmoid zmax r vth v < zmax := by
  simp only [sigmoid]
  have hexp : 0 < Real.exp (-r * (v - vth)) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-r * (v - vth)) := by linarith
  refine ⟨div_pos hz hden, ?_⟩
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Solution 1b: Exact derivative S'(v) = r * S(v) * (1 - S(v) / zmax), strict positivity,
    and sharp global slope bound S'(v) <= r * zmax / 4 (attained at v = vth). -/
theorem solution_sigmoid_deriv_and_max_gain {zmax r vth : ℝ} (hz : 0 < zmax) (hr : 0 < r) (v : ℝ) :
    HasDerivAt (sigmoid zmax r vth)
      (r * sigmoid zmax r vth v * (1 - sigmoid zmax r vth v / zmax)) v ∧
    0 < r * sigmoid zmax r vth v * (1 - sigmoid zmax r vth v / zmax) ∧
    r * sigmoid zmax r vth v * (1 - sigmoid zmax r vth v / zmax) ≤ r * zmax / 4 ∧
    (r * sigmoid zmax r vth vth * (1 - sigmoid zmax r vth vth / zmax) = r * zmax / 4) := by
  have hexp : 0 < Real.exp (-r * (v - vth)) := Real.exp_pos _
  have hden : 1 + Real.exp (-r * (v - vth)) ≠ 0 := by linarith
  have hz_ne : zmax ≠ 0 := ne_of_gt hz
  have hS := solution_sigmoid_bounds (r := r) (vth := vth) hz v
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun x : ℝ => -r * (x - vth)) (-r) v := by
      have h1 : HasDerivAt (fun x : ℝ => x - vth) 1 v := (hasDerivAt_id v).sub_const vth
      simpa using h1.const_mul (-r)
    have he : HasDerivAt (fun x : ℝ => Real.exp (-r * (x - vth)))
        (Real.exp (-r * (v - vth)) * (-r)) v := hlin.exp
    have hd : HasDerivAt (fun x : ℝ => 1 + Real.exp (-r * (x - vth)))
        (Real.exp (-r * (v - vth)) * (-r)) v := he.const_add 1
    have hdiv : HasDerivAt (fun x : ℝ => zmax / (1 + Real.exp (-r * (x - vth))))
        ((0 * (1 + Real.exp (-r * (v - vth))) - zmax * (Real.exp (-r * (v - vth)) * (-r))) /
          (1 + Real.exp (-r * (v - vth))) ^ 2) v :=
      (hasDerivAt_const v zmax).div hd hden
    have hfn : sigmoid zmax r vth = fun x : ℝ => zmax / (1 + Real.exp (-r * (x - vth))) := rfl
    rw [hfn]
    convert hdiv using 1
    field_simp [hden, hz_ne]
    ring
  · have h1 : 0 < 1 - sigmoid zmax r vth v / zmax := by
      have : sigmoid zmax r vth v / zmax < 1 := (div_lt_one hz).mpr hS.2
      linarith
    exact mul_pos (mul_pos hr hS.1) h1
  · set s := sigmoid zmax r vth v
    have hsq : 0 ≤ (s - zmax / 2) ^ 2 := sq_nonneg _
    have hineq : s * (1 - s / zmax) ≤ zmax / 4 := by
      have hdiff : zmax / 4 - s * (1 - s / zmax) = (s - zmax / 2) ^ 2 / zmax := by
        field_simp [hz_ne]
        ring
      have hnn : 0 ≤ (s - zmax / 2) ^ 2 / zmax := div_nonneg hsq (le_of_lt hz)
      linarith
    nlinarith
  · have hmid : sigmoid zmax r vth vth = zmax / 2 := by
      simp only [sigmoid, sub_self, mul_zero, Real.exp_zero]
      ring
    rw [hmid]
    field_simp [hz_ne]
    ring

/-- Solution 1c: Exact inverse of the sigmoid on (0, zmax): S(v) = rho iff v = vStar(rho). -/
theorem solution_sigmoid_inverse_iff {zmax r vth rho : ℝ}
    (hz : 0 < zmax) (hr : 0 < r) (hrho0 : 0 < rho) (hrho1 : rho < zmax) (v : ℝ) :
    sigmoid zmax r vth v = rho ↔ v = vStar zmax r vth rho := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho0
  have hpos : 0 < zmax / rho - 1 := by
    have : 1 < zmax / rho := (one_lt_div hrho0).mpr hrho1
    linarith
  have hden : 0 < 1 + Real.exp (-r * (v - vth)) := by linarith [Real.exp_pos (-r * (v - vth))]
  constructor
  · intro h
    simp only [sigmoid] at h
    have heq : Real.exp (-r * (v - vth)) = zmax / rho - 1 := by
      rw [div_eq_iff (ne_of_gt hden)] at h
      have hmul : rho * Real.exp (-r * (v - vth)) = zmax - rho := by linarith
      rw [eq_sub_iff_add_eq, eq_div_iff hrho_ne]
      linarith
    have hlog := congrArg Real.log heq
    rw [Real.log_exp] at hlog
    simp only [vStar]
    field_simp [hr_ne] at hlog ⊢
    linarith
  · intro hv
    subst hv
    simp only [sigmoid, vStar]
    have harg : -r * (vth - 1 / r * Real.log (zmax / rho - 1) - vth) = Real.log (zmax / rho - 1) := by
      field_simp [hr_ne]
      ring
    rw [harg, Real.exp_log hpos]
    have hsum : 1 + (zmax / rho - 1) = zmax / rho := by ring
    rw [hsum]
    field_simp [hrho_ne, ne_of_gt hz]

/-- Solution 2: Alpha-function PSP kernel h(t) = A a t exp(-a t) satisfies the exact
    second-order ODE h'' + 2 a h' + a^2 h = 0, initial values h(0) = 0, h'(0) = A a,
    and unique stationary peak at t = 1 / a. -/
theorem solution_psp_kernel_ode (A a t : ℝ) (hA : 0 < A) (ha : 0 < a) :
    let h := pspKernel A a
    let h' := fun s : ℝ => A * a * (1 - a * s) * Real.exp (-a * s)
    let h'' := fun s : ℝ => A * a ^ 2 * (a * s - 2) * Real.exp (-a * s)
    HasDerivAt h (h' t) t ∧
    HasDerivAt h' (h'' t) t ∧
    h'' t + 2 * a * h' t + a ^ 2 * h t = 0 ∧
    h 0 = 0 ∧
    h' 0 = A * a ∧
    (h' t = 0 ↔ t = 1 / a) := by
  dsimp only
  have he : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    exact hlin.exp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ => A * a * s) (A * a) t := by
      simpa using (hasDerivAt_id t).const_mul (A * a)
    have hprod : HasDerivAt (fun s : ℝ => (A * a * s) * Real.exp (-a * s))
        ((A * a) * Real.exp (-a * t) + (A * a * t) * (Real.exp (-a * t) * (-a))) t :=
      hlin.mul he
    have hfn : pspKernel A a = fun s : ℝ => (A * a * s) * Real.exp (-a * s) := by
      funext s; simp [pspKernel]
    rw [hfn]
    convert hprod using 1
    ring
  · have hlin : HasDerivAt (fun s : ℝ => A * a * (1 - a * s)) (A * a * (-a)) t := by
      have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
      have h2 : HasDerivAt (fun s : ℝ => 1 - a * s) (-a) t := by simpa using h1.const_sub 1
      exact h2.const_mul (A * a)
    have hprod : HasDerivAt (fun s : ℝ => (A * a * (1 - a * s)) * Real.exp (-a * s))
        ((A * a * (-a)) * Real.exp (-a * t) + (A * a * (1 - a * t)) * (Real.exp (-a * t) * (-a))) t :=
      hlin.mul he
    convert hprod using 1
    ring
  · simp only [pspKernel]
    ring
  · simp [pspKernel]
  · simp
  · have hpos : 0 < A * a * Real.exp (-a * t) := by positivity
    have hfactor : A * a * (1 - a * t) * Real.exp (-a * t) =
        (A * a * Real.exp (-a * t)) * (1 - a * t) := by ring
    rw [hfactor, mul_eq_zero]
    constructor
    · intro h
      have h1 : 1 - a * t = 0 := h.resolve_left (ne_of_gt hpos)
      field_simp [ne_of_gt ha]
      linarith
    · intro ht
      right
      rw [ht]
      field_simp [ne_of_gt ha]
      ring

/-- Solution 3 & Erratum Audit 1 (Formulas 10-12):
    Table 2 builds exact alpha/gamma DC gain invariance (A/a = 13/400, B/b = 11/25).
    Consequently:
    (a) Under the corrected convex readout r_alpha x^alpha + (1 - r_alpha) x^gamma,
        any equal-DC-gain steady state (x^alpha = x^gamma = x*) is preserved identically for all r_alpha;
    (b) Under the printed minus-sign formula r_alpha x^alpha - (1 - r_alpha) x^gamma (Formulas 10-12),
        at the paper's default r_alpha = 1/2 EVERY equal-DC-gain steady state cancels identically to 0,
        and at r_alpha = 0 (pure gamma) every positive PSP is inverted to -x* < 0. -/
theorem solution_multifreq_dc_invariance_and_readout_audit
    (a_g b_g : ℝ) (ha_g : 0 < a_g) (hb_g : 0 < b_g) (r_alpha x_eq : ℝ) :
    let A_a : ℝ := 39 / 10
    let a_a : ℝ := 120
    let B_a : ℝ := 264 / 10
    let b_a : ℝ := 60
    let A_g : ℝ := (325 / 10) * a_g / 1000
    let B_g : ℝ := 440 * b_g / 1000
    (A_a / a_a = 13 / 400 ∧ A_g / a_g = 13 / 400) ∧
    (B_a / b_a = 11 / 25 ∧ B_g / b_g = 11 / 25) ∧
    (convexReadout r_alpha x_eq x_eq = x_eq) ∧
    (printedReadout (1 / 2) x_eq x_eq = 0) ∧
    (printedReadout 0 x_eq x_eq = -x_eq) := by
  dsimp only [convexReadout, printedReadout]
  have hag_ne : a_g ≠ 0 := ne_of_gt ha_g
  have hbg_ne : b_g ≠ 0 := ne_of_gt hb_g
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, by ring, by ring, by ring⟩
  · field_simp [hag_ne]; ring
  · field_simp [hbg_ne]; ring

/-- Solution 4 (Erratum Audit 2, Formula 7):
    Placing K C sum M_{ij} S(...) outside A a (...) in dy_{1,i}/dt yields a steady-state coupling
    gain of 1 / a^2 instead of A / a. For Table 2's alpha (a_a = 120) vs gamma (a_g = 660) bands,
    the corrected steady-state coupling gain ratio is 1 (exact scale invariance), whereas the printed
    formula attenuates gamma-band long-range coupling by (120 / 660)^2 = 4 / 121 (a 30.25x distortion). -/
theorem solution_coupling_scaling_audit :
    let a_a : ℝ := 120
    let a_g : ℝ := 660
    let A_a : ℝ := 39 / 10
    let A_g : ℝ := (325 / 10) * a_g / 1000
    let corrected_gain_a := (A_a * a_a) / a_a ^ 2
    let corrected_gain_g := (A_g * a_g) / a_g ^ 2
    let printed_gain_a := 1 / a_a ^ 2
    let printed_gain_g := 1 / a_g ^ 2
    corrected_gain_g / corrected_gain_a = 1 ∧
    printed_gain_g / printed_gain_a = 4 / 121 := by
  dsimp only
  norm_num

/-- Solution 5a: Complete equilibrium classification for the 7D single-node Jansen-Rit + ISP ODE.
    No interior homeostatic equilibrium (c4 != C4min) can exist outside 0 < rho < zmax. -/
theorem solution_isp_no_interior_outside_bounds (P : JansenRitISPParams)
    (x0 y0 x1 y1 x2 y2 c4 : ℝ)
    (heq : IsSingleNodeISPEquilibrium P x0 y0 x1 y1 x2 y2 c4)
    (hout : P.rho ≤ 0 ∨ P.zmax ≤ P.rho) :
    c4 = P.C4min := by
  rcases heq with ⟨_, _, _, _, _, _, hisp⟩
  have hzinh : 0 < sigmoid P.zmax P.r P.vth (P.C3 * x0) :=
    (solution_sigmoid_bounds (r := P.r) (vth := P.vth) P.hzmax _).1
  have hzpyr := solution_sigmoid_bounds (r := P.r) (vth := P.vth) P.hzmax (x1 - x2)
  have hdiff_ne : sigmoid P.zmax P.r P.vth (x1 - x2) - P.rho ≠ 0 := by
    rcases hout with hle | hge <;> linarith
  have h1 : sigmoid P.zmax P.r P.vth (P.C3 * x0) *
      (sigmoid P.zmax P.r P.vth (x1 - x2) - P.rho) ≠ 0 :=
    mul_ne_zero (ne_of_gt hzinh) hdiff_ne
  have h2 : c4 / P.C - P.C4min / P.C = 0 := (mul_eq_zero.mp hisp).resolve_left h1
  have hC : P.C ≠ 0 := ne_of_gt P.hC
  field_simp [hC] at h2
  linarith

/-- Solution 5b: Exact closed-form interior homeostatic equilibrium and affine adaptation law.
    For 0 < rho < zmax, an interior equilibrium (c4 != C4min) is uniquely pinned to:
      y0 = y1 = y2 = 0,  x0 = (A/a) rho,  x1 - x2 = vStar(rho),  c4 = C4Star(P),
    and satisfies c4 > C4min iff p_in > pCrit(P), with strictly positive affine slope dC4*/dp_in > 0. -/
theorem solution_isp_interior_equilibrium_unique (P : JansenRitISPParams)
    (hrho0 : 0 < P.rho) (hrho1 : P.rho < P.zmax)
    (x0 y0 x1 y1 x2 y2 c4 : ℝ) :
    (IsSingleNodeISPEquilibrium P x0 y0 x1 y1 x2 y2 c4 ∧ c4 ≠ P.C4min) ↔
      (y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧
       x0 = (P.A / P.a) * P.rho ∧
       x1 = (P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho))) ∧
       x2 = x1 - vStar P.zmax P.r P.vth P.rho ∧
       c4 = C4Star P ∧
       C4Star P ≠ P.C4min) := by
  have ha : P.a ≠ 0 := ne_of_gt P.ha
  have hb : P.b ≠ 0 := ne_of_gt P.hb
  have hB : P.B ≠ 0 := ne_of_gt P.hB
  have hC : P.C ≠ 0 := ne_of_gt P.hC
  have hzinh_star : 0 < sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho)) :=
    (solution_sigmoid_bounds (r := P.r) (vth := P.vth) P.hzmax _).1
  have hBb_pos : 0 < (P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho)) :=
    mul_pos (div_pos P.hB P.hb) hzinh_star
  constructor
  · rintro ⟨⟨hy0, hfx0, hy1, hfx1, hy2, hfx2, hisp⟩, hc4ne⟩
    have hfactor : c4 / P.C - P.C4min / P.C ≠ 0 := by
      intro h0
      apply hc4ne
      field_simp [hC] at h0
      linarith
    have hzinh : 0 < sigmoid P.zmax P.r P.vth (P.C3 * x0) :=
      (solution_sigmoid_bounds (r := P.r) (vth := P.vth) P.hzmax _).1
    have hsp : sigmoid P.zmax P.r P.vth (x1 - x2) = P.rho := by
      have h1 : sigmoid P.zmax P.r P.vth (P.C3 * x0) *
          (sigmoid P.zmax P.r P.vth (x1 - x2) - P.rho) = 0 :=
        (mul_eq_zero.mp hisp).resolve_right hfactor
      have h2 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hzinh)
      linarith
    have hv : x1 - x2 = vStar P.zmax P.r P.vth P.rho :=
      (solution_sigmoid_inverse_iff P.hzmax P.hr hrho0 hrho1 (x1 - x2)).mp hsp
    have hx0 : x0 = (P.A / P.a) * P.rho := by
      rw [hy0, hsp] at hfx0
      have h1 : P.a * (P.A * P.rho - P.a * x0) = 0 := by linarith
      have h2 : P.A * P.rho - P.a * x0 = 0 := (mul_eq_zero.mp h1).resolve_left ha
      field_simp [ha]
      linarith
    have hx1 : x1 = (P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho))) := by
      rw [hy1, hx0] at hfx1
      set s1 := sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho))
      have h1 : P.a * (P.A * (P.p_in + P.C2 * s1) - P.a * x1) = 0 := by linarith
      have h2 : P.A * (P.p_in + P.C2 * s1) - P.a * x1 = 0 :=
        (mul_eq_zero.mp h1).resolve_left ha
      field_simp [ha]
      linarith
    have hx2 : x2 = x1 - vStar P.zmax P.r P.vth P.rho := by linarith
    have hc4 : c4 = C4Star P := by
      rw [hy2, hx0] at hfx2
      set s3 := sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho))
      have h1 : P.b * (P.B * c4 * s3 - P.b * x2) = 0 := by linarith
      have h2 : P.B * c4 * s3 - P.b * x2 = 0 :=
        (mul_eq_zero.mp h1).resolve_left hb
      have hx2_eq : x2 = (P.B / P.b) * c4 * s3 := by
        field_simp [hb]
        linarith
      simp only [C4Star]
      have hden : (P.B / P.b) * s3 ≠ 0 := ne_of_gt hBb_pos
      rw [eq_div_iff hden]
      rw [← hx1, ← hx2]
      linarith
    exact ⟨hy0, hy1, hy2, hx0, hx1, hx2, hc4, hc4 ▸ hc4ne⟩
  · rintro ⟨hy0, hy1, hy2, hx0, hx1, hx2, hc4, hne⟩
    have hv : x1 - x2 = vStar P.zmax P.r P.vth P.rho := by linarith
    have hsp : sigmoid P.zmax P.r P.vth (x1 - x2) = P.rho :=
      (solution_sigmoid_inverse_iff P.hzmax P.hr hrho0 hrho1 (x1 - x2)).mpr hv
    refine ⟨⟨hy0, ?_, hy1, ?_, hy2, ?_, ?_⟩, hc4.symm ▸ hne⟩
    · rw [hy0, hsp, hx0]; field_simp [ha]; ring
    · rw [hy1, hx0, hx1]; field_simp [ha]; ring
    · rw [hy2, hx0, hc4]
      simp only [C4Star]
      have hden : (P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho)) ≠ 0 :=
        ne_of_gt hBb_pos
      have hmul : ((P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho)))
          - vStar P.zmax P.r P.vth P.rho) /
          ((P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho))) *
          ((P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho))) =
          (P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho)))
          - vStar P.zmax P.r P.vth P.rho := div_mul_cancel₀ _ hden
      have hx2_val : x2 = (P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho)))
          - vStar P.zmax P.r P.vth P.rho := by rw [hx2, hx1]
      rw [hx2_val]
      have hrew : P.B * P.b *
          (((P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho)))
            - vStar P.zmax P.r P.vth P.rho) /
            ((P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho))) *
            sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho))) =
          P.b ^ 2 *
          (((P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho)))
            - vStar P.zmax P.r P.vth P.rho) /
            ((P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho))) *
            ((P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho)))) := by
        field_simp [hb]
      rw [hrew, hmul]
      ring
    · rw [hsp]; ring

/-- Solution 5c: Exact feasibility threshold C4Star(P) > C4min iff p_in > pCrit(P). -/
theorem solution_isp_feasibility_threshold (P : JansenRitISPParams) :
    C4Star P > P.C4min ↔ P.p_in > pCrit P := by
  have hA : 0 < P.A := P.hA
  have ha : 0 < P.a := P.ha
  have hB : 0 < P.B := P.hB
  have hb : 0 < P.b := P.hb
  have hzinh : 0 < sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho)) :=
    (solution_sigmoid_bounds (r := P.r) (vth := P.vth) P.hzmax _).1
  have hden : 0 < (P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho)) :=
    mul_pos (div_pos hB hb) hzinh
  have hAa : 0 < P.A / P.a := div_pos hA ha
  simp only [C4Star, pCrit, gt_iff_lt, lt_div_iff₀ hden]
  set s1 := sigmoid P.zmax P.r P.vth (P.C1 * ((P.A / P.a) * P.rho))
  set s3 := sigmoid P.zmax P.r P.vth (P.C3 * ((P.A / P.a) * P.rho))
  set vs := vStar P.zmax P.r P.vth P.rho
  constructor
  · intro h
    have h1 : P.C4min * ((P.B / P.b) * s3) + vs < (P.A / P.a) * (P.p_in + P.C2 * s1) := by linarith
    have h2 : (P.a / P.A) * (vs + (P.B / P.b) * P.C4min * s3) < P.p_in + P.C2 * s1 := by
      have hm := mul_lt_mul_of_pos_left h1 (div_pos ha hA)
      have hcancel : (P.a / P.A) * ((P.A / P.a) * (P.p_in + P.C2 * s1)) = P.p_in + P.C2 * s1 := by
        field_simp [ne_of_gt hA, ne_of_gt ha]
      have hcomm : (P.a / P.A) * (P.C4min * ((P.B / P.b) * s3) + vs) =
          (P.a / P.A) * (vs + (P.B / P.b) * P.C4min * s3) := by ring
      linarith
    linarith
  · intro h
    have h1 : (P.a / P.A) * (vs + (P.B / P.b) * P.C4min * s3) < P.p_in + P.C2 * s1 := by linarith
    have hm := mul_lt_mul_of_pos_left h1 hAa
    have hcancel : (P.A / P.a) * ((P.a / P.A) * (vs + (P.B / P.b) * P.C4min * s3)) =
        vs + (P.B / P.b) * P.C4min * s3 := by
      field_simp [ne_of_gt hA, ne_of_gt ha]
    linarith

/-- Solution 6: Exact 7x7 Jacobian determinant identity on the interior homeostatic branch
    and unconditional impossibility of saddle-node bifurcations for C4 > C4min.
    Every gain A, C1, C2, C3, s1, s2 cancels identically from det(J7)! -/
theorem solution_jacobian7D_det_and_no_saddle_node
    (A a B b C1 C2 C3 C c4 c4min tau s0 s1 s2 zinh : ℝ)
    (ha : 0 < a) (hB : 0 < B) (hb : 0 < b) (hC : 0 < C) (htau : 0 < tau)
    (hs0 : 0 < s0) (hzinh : 0 < zinh) :
    Matrix.det (jacobian7D A a B b C1 C2 C3 C c4 c4min tau s0 s1 s2 zinh) =
      -B * a ^ 4 * b * s0 * zinh ^ 2 * (c4 - c4min) / (C * tau) ∧
    (c4min < c4 →
      Matrix.det (jacobian7D A a B b C1 C2 C3 C c4 c4min tau s0 s1 s2 zinh) < 0) ∧
    (Matrix.det (jacobian7D A a B b C1 C2 C3 C c4 c4min tau s0 s1 s2 zinh) = 0 ↔
      c4 = c4min) := by
  -- Evaluate det(J7) via one elementary column addition (col 4 += col 2) + row/col permutation
  -- reducing J7 * E identically to a lower-triangular matrix (zero 7! expansion!)
  have hdet : Matrix.det (jacobian7D A a B b C1 C2 C3 C c4 c4min tau s0 s1 s2 zinh) =
      -B * a ^ 4 * b * s0 * zinh ^ 2 * (c4 - c4min) / (C * tau) := by
    set g : ℝ := zinh * s0 * (c4 - c4min) / (tau * C)
    set J := jacobian7D A a B b C1 C2 C3 C c4 c4min tau s0 s1 s2 zinh
    -- Elementary upper-triangular matrix E adding column 2 to column 4 (det E = 1)
    let E : Matrix (Fin 7) (Fin 7) ℝ :=
      Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) + (if i = 2 ∧ j = 4 then 1 else 0)
    have hE_upper : E.BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [E]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hE_upper]
      simp [E, Fin.prod_univ_succ]
    -- Closed-form matrix product JE = J * E (col 4 += col 2)
    let JE : Matrix (Fin 7) (Fin 7) ℝ :=
      !![0, 1, 0, 0, 0, 0, 0;
         -(a ^ 2), -2 * a, A * a * s0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0;
         A * a * C1 * C2 * s1, 0, -(a ^ 2), -2 * a, -(a ^ 2), 0, 0;
         0, 0, 0, 0, 0, 1, 0;
         B * b * c4 * C3 * s2, 0, 0, 0, -(b ^ 2), -2 * b, B * b * zinh;
         0, 0, g, 0, 0, 0, 0]
    have hJE_eq : J * E = JE := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, E, JE, jacobian7D, g, Matrix.mul_apply, Fin.sum_univ_succ]
    -- Row permutation sigma = [0, 2, 4, 6, 1, 3, 5] (sign = +1)
    let σ : Equiv.Perm (Fin 7) :=
      (Equiv.swap (1 : Fin 7) 4 * Equiv.swap 1 2) * (Equiv.swap 3 5 * Equiv.swap 3 6)
    -- Column permutation tau_p = [1, 3, 5, 2, 0, 4, 6] (sign = -1)
    let τ : Equiv.Perm (Fin 7) :=
      Equiv.swap (0 : Fin 7) 4 * Equiv.swap 0 5 * Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 1
    have hσ_sign : Equiv.Perm.sign σ = 1 := by
      simp [σ, Equiv.Perm.sign_mul]
    have hτ_sign : Equiv.Perm.sign τ = -1 := by
      simp [τ, Equiv.Perm.sign_mul]
    have hσ_val : ∀ k : Fin 7, σ k = ![0, 2, 4, 6, 1, 3, 5] k := by decide
    have hτ_val : ∀ k : Fin 7, τ k = ![1, 3, 5, 2, 0, 4, 6] k := by decide
    let M : Matrix (Fin 7) (Fin 7) ℝ := JE.submatrix σ τ
    have hM_lower : M.BlockTriangular OrderDual.toDual := by
      intro i j hij
      change JE (σ i) (τ j) = 0
      rw [hσ_val i, hτ_val j]
      have hlt : i < j := hij
      fin_cases i <;> fin_cases j <;>
        first
        | (exfalso; revert hlt; decide)
        | rfl
    have hM_det : M.det = (1 : ℝ) * 1 * 1 * g * (-(a ^ 2)) * (-(a ^ 2)) * (B * b * zinh) := by
      rw [Matrix.det_of_isLowerTriangular _ hM_lower]
      have hdiag : ∀ k : Fin 7, M k k = JE (![0, 2, 4, 6, 1, 3, 5] k) (![1, 3, 5, 2, 0, 4, 6] k) := by
        intro k
        change JE (σ k) (τ k) = _
        rw [hσ_val k, hτ_val k]
      rw [Fin.prod_univ_seven]
      simp only [hdiag]
      change (1 : ℝ) * 1 * 1 * g * (-(a ^ 2)) * (-(a ^ 2)) * (B * b * zinh) = _
      rfl
    have hM_rel : M.det = (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign τ : ℝ) * JE.det) := by
      have h1 : M = (JE.submatrix id τ).submatrix σ id := rfl
      rw [h1, Matrix.det_permute, Matrix.det_permute']
    have hJE_det : JE.det = J.det := by
      rw [← hJE_eq, Matrix.det_mul, hE_det, mul_one]
    rw [hσ_sign, hτ_sign, hJE_det] at hM_rel
    have hJ_det : J.det = -(B * b * zinh) * (a ^ 4 * g) := by
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hM_rel
      linarith [hM_det, hM_rel]
    rw [hJ_det]
    have hCne : C ≠ 0 := ne_of_gt hC
    have htaune : tau ≠ 0 := ne_of_gt htau
    simp only [g]
    field_simp [hCne, htaune]
  refine ⟨hdet, ?_, ?_⟩
  · intro hc4
    rw [hdet]
    have hnum : 0 < B * a ^ 4 * b * s0 * zinh ^ 2 * (c4 - c4min) := by
      have hdiff : 0 < c4 - c4min := by linarith
      positivity
    have hden : 0 < C * tau := mul_pos hC htau
    have hfrac : 0 < B * a ^ 4 * b * s0 * zinh ^ 2 * (c4 - c4min) / (C * tau) :=
      div_pos hnum hden
    have hneg : -B * a ^ 4 * b * s0 * zinh ^ 2 * (c4 - c4min) / (C * tau) =
        -(B * a ^ 4 * b * s0 * zinh ^ 2 * (c4 - c4min) / (C * tau)) := by ring
    linarith
  · rw [hdet]
    have hden : C * tau ≠ 0 := ne_of_gt (mul_pos hC htau)
    have hpre : -B * a ^ 4 * b * s0 * zinh ^ 2 ≠ 0 := by
      have hpos : 0 < B * a ^ 4 * b * s0 * zinh ^ 2 := by positivity
      linarith
    rw [div_eq_zero_iff]
    constructor
    · intro h
      have hnum : -B * a ^ 4 * b * s0 * zinh ^ 2 * (c4 - c4min) = 0 := h.resolve_right hden
      have hdiff : c4 - c4min = 0 := (mul_eq_zero.mp hnum).resolve_left hpre
      linarith
    · intro hc4
      left
      rw [hc4]
      ring

end BioProblems.JansenRitHomeostaticPlasticity
