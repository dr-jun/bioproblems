import BioProblems.Statements.SEIRPrevalencePeak

/-!
# Clean-Room Proof: Local Curvature, Asymmetry, and Implicit Peak Equation of an SEIR Prevalence Peak

Independent clean-room formalization of the constant-rate SEIR prevalence peak theorem (`mo-368021`).
Derives exact exponential susceptible-recovered coupling, total population conservation, the implicit
second-order ODE for `R(t)`, iterated derivatives `I''`, `I'''`, `I''''`, `I'''''` along the flow,
strict negativity of `I'''''` whenever `I''' = 0`, and the second-order Taylor remainder via the
mean value theorem.
-/

namespace BioProblems.Proofs.SEIRPrevalencePeak

open Set Filter
open scoped Topology Asymptotics
open BioProblems.Statements.SEIRPrevalencePeak

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {d₁ d₂ t : ℝ}
    (hf : HasDerivAt f d₁ t) (hfg : ∀ x, f x = g x) (hd : d₁ = d₂) :
    HasDerivAt g d₂ t := by
  have : f = g := funext hfg
  subst this; subst hd; exact hf

private lemma is_const_on_open_preconnected {U : Set ℝ} (_hU : IsOpen U) (hconn : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ∀ t ∈ U, HasDerivAt f 0 t) {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) :
    f b = f a := by
  have hconv : Convex ℝ U := hconn.convex
  have hcont : ContinuousOn f U := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior U) := fun x hx =>
    (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hzero : ∀ x ∈ interior U, deriv f x = 0 := fun x hx =>
    (hf x (interior_subset hx)).deriv
  have hmono : MonotoneOn f U :=
    monotoneOn_of_deriv_nonneg hconv hcont hdiff (fun x hx => by rw [hzero x hx])
  have hanti : AntitoneOn f U :=
    antitoneOn_of_deriv_nonpos hconv hcont hdiff (fun x hx => by rw [hzero x hx])
  rcases le_total a b with hab | hba
  · exact le_antisymm (hanti ha hb hab) (hmono ha hb hab)
  · exact le_antisymm (hmono hb ha hba) (hanti hb ha hba)

private lemma hasDerivAt_deriv_of_eqOn {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ U, deriv f x = g x) {t d : ℝ} (ht : t ∈ U) (hg : HasDerivAt g d t) :
    HasDerivAt (deriv f) d t := by
  have heq : deriv f =ᶠ[𝓝 t] g := Filter.eventuallyEq_of_mem (hU.mem_nhds ht) hfg
  exact hg.congr_of_eventuallyEq heq

private lemma taylor2_isLittleO {U : Set ℝ} (hU : IsOpen U) {I : ℝ → ℝ} {t c : ℝ} (ht : t ∈ U)
    (hI : ∀ x ∈ U, DifferentiableAt ℝ I x) (hI'0 : deriv I t = 0)
    (hI'' : HasDerivAt (deriv I) c t) :
    (fun z => I z - (I t + c / 2 * (z - t) ^ 2)) =o[𝓝 t] (fun z => (z - t) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlo : (fun u => deriv I u - c * (u - t)) =o[𝓝 t] (fun u => u - t) := by
    simpa [hI'0, mul_comm] using hI''.isLittleO
  have hmem1 : ∀ᶠ u in 𝓝 t, ‖deriv I u - c * (u - t)‖ ≤ ε * ‖u - t‖ :=
    (Asymptotics.isLittleO_iff.mp hlo) hε
  obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff.mp (hmem1.and (hU.mem_nhds ht))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδpos, ?_⟩
  intro z hz
  let φ : ℝ → ℝ := fun u => I u - (I t + c / 2 * (u - t) ^ 2)
  have hφ_deriv : ∀ u ∈ U, HasDerivAt φ (deriv I u - c * (u - t)) u := by
    intro u hu
    have h1 : HasDerivAt I (deriv I u) u := (hI u hu).hasDerivAt
    have hsub : HasDerivAt (fun x : ℝ => x - t) 1 u := (hasDerivAt_id' u).sub_const t
    have hsq : HasDerivAt (fun x : ℝ => (x - t) ^ 2) (2 * (u - t) ^ 1 * 1) u := hsub.pow 2
    have hmul : HasDerivAt (fun x : ℝ => c / 2 * (x - t) ^ 2) (c / 2 * (2 * (u - t) ^ 1 * 1)) u :=
      hsq.const_mul (c / 2)
    have h2 : HasDerivAt (fun x : ℝ => I t + c / 2 * (x - t) ^ 2) (c * (u - t)) u :=
      hasDerivAt_congr (hmul.const_add (I t)) (fun _ => rfl) (by ring)
    exact hasDerivAt_congr (h1.sub h2) (fun _ => by simp only [φ, Pi.sub_apply]) rfl
  have hφt : φ t = 0 := by simp [φ]
  have hseg_sub : segment ℝ t z ⊆ Metric.ball t δ :=
    (convex_ball t δ).segment_subset (Metric.mem_ball_self hδpos) hz
  have hbound : ∀ u ∈ segment ℝ t z, ‖deriv I u - c * (u - t)‖ ≤ ε * ‖z - t‖ := by
    intro u hu
    have huball : dist u t < δ := hseg_sub hu
    have hle1 : ‖deriv I u - c * (u - t)‖ ≤ ε * ‖u - t‖ := (hball huball).1
    have hut_le : ‖u - t‖ ≤ ‖z - t‖ := by
      rw [segment_eq_image] at hu
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hu
      have hdiff : (1 - s) • t + s • z - t = s * (z - t) := by
        simp only [smul_eq_mul]; ring
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1
    exact hle1.trans (mul_le_mul_of_nonneg_left hut_le hε.le)
  have hdiff_seg : ∀ u ∈ segment ℝ t z, HasDerivWithinAt φ (deriv I u - c * (u - t)) (segment ℝ t z) u :=
    fun u hu => (hφ_deriv u (hball (hseg_sub hu)).2).hasDerivWithinAt
  have hmvt := (convex_segment t z).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff_seg hbound (left_mem_segment ℝ t z) (right_mem_segment ℝ t z)
  rw [hφt, sub_zero] at hmvt
  simpa [φ, Real.norm_eq_abs, pow_two, mul_assoc] using hmvt

private lemma poly_I5_neg (b k g s i e : ℝ) (hb : 0 < b) (hk : 0 < k) (hs : 0 < s) (hi : 0 < i)
    (hbslt : b * s < g) (he : k * e = g * i)
    (h3 : -k * b ^ 2 * s * i ^ 2 - (k + g) * (k * (b * s - g) * i) = 0) :
    -3 * e ^ 2 * s * b ^ 2 * k ^ 3
    + 6 * e * i ^ 2 * s * b ^ 3 * k ^ 2
    + 13 * e * i * s * b ^ 2 * g * k ^ 2
    + 7 * e * i * s * b ^ 2 * k ^ 3
    + e * s ^ 2 * b ^ 2 * k ^ 3
    + 3 * e * s * b * g ^ 2 * k ^ 2
    + 4 * e * s * b * g * k ^ 3
    + 3 * e * s * b * k ^ 4
    + e * g ^ 4 * k + e * g ^ 3 * k ^ 2 + e * g ^ 2 * k ^ 3
    + e * g * k ^ 4 + e * k ^ 5
    - i ^ 4 * s * b ^ 4 * k - 7 * i ^ 3 * s * b ^ 3 * g * k
    - i ^ 3 * s * b ^ 3 * k ^ 2 - 5 * i ^ 2 * s ^ 2 * b ^ 3 * k ^ 2
    - 11 * i ^ 2 * s * b ^ 2 * g ^ 2 * k - 4 * i ^ 2 * s * b ^ 2 * g * k ^ 2
    - i ^ 2 * s * b ^ 2 * k ^ 3 - 3 * i * s ^ 2 * b ^ 2 * g * k ^ 2
    - 2 * i * s ^ 2 * b ^ 2 * k ^ 3 - 4 * i * s * b * g ^ 3 * k
    - 3 * i * s * b * g ^ 2 * k ^ 2 - 2 * i * s * b * g * k ^ 3
    - i * s * b * k ^ 4 - i * g ^ 5 < 0 := by
  have he_val : e = g * i / k := by
    have hkne : k ≠ 0 := hk.ne'
    field_simp [hkne]; linarith
  have hi_val : i = (k + g) * (g - b * s) / (b ^ 2 * s) := by
    have hfact : k * i * (b ^ 2 * s * i - (k + g) * (g - b * s)) = 0 := by linarith
    have hpos : k * i ≠ 0 := (mul_pos hk hi).ne'
    have hlin : b ^ 2 * s * i = (k + g) * (g - b * s) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hpos)
    have hden : b ^ 2 * s ≠ 0 := (mul_pos (sq_pos_of_pos hb) hs).ne'
    field_simp [hden]; linarith
  set u : ℝ := g - b * s with hu_def
  have hu_pos : 0 < u := by linarith
  set x : ℝ := b * s with hx_def
  have hx_pos : 0 < x := mul_pos hb hs
  have hg_pos : 0 < g := by linarith
  have hnum_pos : 0 < u ^ 3 * k * (k + g) ^ 2 *
      (x * ((x - k / 2) ^ 2 + 3 * k ^ 2 / 4) +
        3 * x ^ 2 * u + 3 * x * u ^ 2 + 4 * x * u * k + u ^ 3 + 2 * u ^ 2 * k + u * k ^ 2) := by
    positivity
  have hden_pos : 0 < b ^ 4 * s ^ 3 := by positivity
  have hid :
      -3 * e ^ 2 * s * b ^ 2 * k ^ 3
      + 6 * e * i ^ 2 * s * b ^ 3 * k ^ 2
      + 13 * e * i * s * b ^ 2 * g * k ^ 2
      + 7 * e * i * s * b ^ 2 * k ^ 3
      + e * s ^ 2 * b ^ 2 * k ^ 3
      + 3 * e * s * b * g ^ 2 * k ^ 2
      + 4 * e * s * b * g * k ^ 3
      + 3 * e * s * b * k ^ 4
      + e * g ^ 4 * k + e * g ^ 3 * k ^ 2 + e * g ^ 2 * k ^ 3
      + e * g * k ^ 4 + e * k ^ 5
      - i ^ 4 * s * b ^ 4 * k - 7 * i ^ 3 * s * b ^ 3 * g * k
      - i ^ 3 * s * b ^ 3 * k ^ 2 - 5 * i ^ 2 * s ^ 2 * b ^ 3 * k ^ 2
      - 11 * i ^ 2 * s * b ^ 2 * g ^ 2 * k - 4 * i ^ 2 * s * b ^ 2 * g * k ^ 2
      - i ^ 2 * s * b ^ 2 * k ^ 3 - 3 * i * s ^ 2 * b ^ 2 * g * k ^ 2
      - 2 * i * s ^ 2 * b ^ 2 * k ^ 3 - 4 * i * s * b * g ^ 3 * k
      - 3 * i * s * b * g ^ 2 * k ^ 2 - 2 * i * s * b * g * k ^ 3
      - i * s * b * k ^ 4 - i * g ^ 5
      = -(u ^ 3 * k * (k + g) ^ 2 *
          (x * ((x - k / 2) ^ 2 + 3 * k ^ 2 / 4) +
            3 * x ^ 2 * u + 3 * x * u ^ 2 + 4 * x * u * k + u ^ 3 + 2 * u ^ 2 * k + u * k ^ 2)) /
          (b ^ 4 * s ^ 3) := by
    rw [he_val, hi_val, hu_def, hx_def]
    have hkne : k ≠ 0 := hk.ne'
    have hbne : b ≠ 0 := hb.ne'
    have hsne : s ≠ 0 := hs.ne'
    field_simp [hkne, hbne, hsne]
    ring
  rw [hid]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos

theorem solution_main : Target := by
  intro U hU hconn b k g M hb hk hg S E I R hflow h0U hS0 hE0 hI0 hR0
  have hS_d : ∀ t ∈ U, HasDerivAt S (-b * S t * I t) t := fun t ht => (hflow t ht).1
  have hE_d : ∀ t ∈ U, HasDerivAt E (b * S t * I t - k * E t) t := fun t ht => (hflow t ht).2.1
  have hI_d : ∀ t ∈ U, HasDerivAt I (k * E t - g * I t) t := fun t ht => (hflow t ht).2.2.1
  have hR_d : ∀ t ∈ U, HasDerivAt R (g * I t) t := fun t ht => (hflow t ht).2.2.2
  have hR_deriv : ∀ t ∈ U, deriv R t = g * I t := fun t ht => (hR_d t ht).deriv
  have hI_deriv : ∀ t ∈ U, deriv I t = k * E t - g * I t := fun t ht => (hI_d t ht).deriv
  have hR0_deriv : deriv R 0 = g := by
    rw [hR_deriv 0 h0U, hI0, mul_one]
  have htot : ∀ t ∈ U, S t + E t + I t + R t = M := by
    intro t ht
    have hconst := is_const_on_open_preconnected hU hconn
      (f := fun x => S x + E x + I x + R x) (fun x hx =>
        hasDerivAt_congr ((((hS_d x hx).add (hE_d x hx)).add (hI_d x hx)).add (hR_d x hx))
          (fun _ => by simp only [Pi.add_apply]) (by ring)) h0U ht
    rw [hconst, hS0, hE0, hI0, hR0]
    ring
  have hS_exp : ∀ t ∈ U, S t = (M - 1) * Real.exp (-(b / g) * R t) := by
    intro t ht
    have hconst := is_const_on_open_preconnected hU hconn
      (f := fun x => S x * Real.exp ((b / g) * R x)) (fun x hx => by
        have hexp : HasDerivAt (fun y => Real.exp ((b / g) * R y))
            (Real.exp ((b / g) * R x) * ((b / g) * (g * I x))) x :=
          (Real.hasDerivAt_exp _).comp x ((hR_d x hx).const_mul (b / g))
        exact hasDerivAt_congr ((hS_d x hx).mul hexp) (fun _ => by simp only [Pi.mul_apply]) (by
          have hgne : g ≠ 0 := hg.ne'
          field_simp [hgne]
          ring)) h0U ht
    rw [hS0, hR0, mul_zero, Real.exp_zero, mul_one] at hconst
    calc S t = S t * Real.exp ((b / g) * R t) * Real.exp (-(b / g) * R t) := by
          rw [mul_assoc, ← Real.exp_add]
          have : (b / g) * R t + -(b / g) * R t = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
      _ = (M - 1) * Real.exp (-(b / g) * R t) := by rw [hconst]
  have hR_dd : ∀ t ∈ U, HasDerivAt (deriv R) (g * (k * E t - g * I t)) t := fun t ht =>
    hasDerivAt_deriv_of_eqOn hU hR_deriv ht ((hI_d t ht).const_mul g)
  let f1 : ℝ → ℝ := fun x => k * E x - g * I x
  let f2 : ℝ → ℝ := fun x => k * b * S x * I x - k * (k + g) * E x + g ^ 2 * I x
  let f3 : ℝ → ℝ := fun x =>
    k * b * (-b * S x * I x * I x + S x * (k * E x - g * I x))
    - k * (k + g) * (b * S x * I x - k * E x) + g ^ 2 * (k * E x - g * I x)
  let f4 : ℝ → ℝ := fun x =>
    -3 * E x * I x * S x * b ^ 2 * k ^ 2
    - 2 * E x * S x * b * g * k ^ 2 - 2 * E x * S x * b * k ^ 3
    - E x * g ^ 3 * k - E x * g ^ 2 * k ^ 2 - E x * g * k ^ 3 - E x * k ^ 4
    + I x ^ 3 * S x * b ^ 3 * k + 4 * I x ^ 2 * S x * b ^ 2 * g * k
    + I x ^ 2 * S x * b ^ 2 * k ^ 2 + I x * S x ^ 2 * b ^ 2 * k ^ 2
    + 3 * I x * S x * b * g ^ 2 * k + 2 * I x * S x * b * g * k ^ 2
    + I x * S x * b * k ^ 3 + I x * g ^ 4
  let f5 : ℝ → ℝ := fun x =>
    -3 * E x ^ 2 * S x * b ^ 2 * k ^ 3
    + 6 * E x * I x ^ 2 * S x * b ^ 3 * k ^ 2
    + 13 * E x * I x * S x * b ^ 2 * g * k ^ 2
    + 7 * E x * I x * S x * b ^ 2 * k ^ 3
    + E x * S x ^ 2 * b ^ 2 * k ^ 3
    + 3 * E x * S x * b * g ^ 2 * k ^ 2
    + 4 * E x * S x * b * g * k ^ 3
    + 3 * E x * S x * b * k ^ 4
    + E x * g ^ 4 * k + E x * g ^ 3 * k ^ 2 + E x * g ^ 2 * k ^ 3
    + E x * g * k ^ 4 + E x * k ^ 5
    - I x ^ 4 * S x * b ^ 4 * k - 7 * I x ^ 3 * S x * b ^ 3 * g * k
    - I x ^ 3 * S x * b ^ 3 * k ^ 2 - 5 * I x ^ 2 * S x ^ 2 * b ^ 3 * k ^ 2
    - 11 * I x ^ 2 * S x * b ^ 2 * g ^ 2 * k - 4 * I x ^ 2 * S x * b ^ 2 * g * k ^ 2
    - I x ^ 2 * S x * b ^ 2 * k ^ 3 - 3 * I x * S x ^ 2 * b ^ 2 * g * k ^ 2
    - 2 * I x * S x ^ 2 * b ^ 2 * k ^ 3 - 4 * I x * S x * b * g ^ 3 * k
    - 3 * I x * S x * b * g ^ 2 * k ^ 2 - 2 * I x * S x * b * g * k ^ 3
    - I x * S x * b * k ^ 4 - I x * g ^ 5
  have hf1_d : ∀ t ∈ U, HasDerivAt f1 (f2 t) t := fun t ht =>
    hasDerivAt_congr (((hE_d t ht).const_mul k).sub ((hI_d t ht).const_mul g))
      (fun _ => by simp only [f1, Pi.sub_apply]) (by dsimp [f2]; ring)
  have hf2_d : ∀ t ∈ U, HasDerivAt f2 (f3 t) t := fun t ht =>
    hasDerivAt_congr
      ((((hS_d t ht).mul (hI_d t ht)).const_mul (k * b)).sub
        ((hE_d t ht).const_mul (k * (k + g))) |>.add ((hI_d t ht).const_mul (g ^ 2)))
      (fun x => by simp only [f2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
      (by simp only [f3])
  have hf3_d : ∀ t ∈ U, HasDerivAt f3 (f4 t) t := by
    intro t ht
    have hS := hS_d t ht
    have hE := hE_d t ht
    have hI := hI_d t ht
    have hSI := hS.mul hI
    have hSII := hSI.mul hI
    have hSE := hS.mul hE
    have h1 := ((hSII.const_mul (-b)).add ((hSE.const_mul k).sub (hSI.const_mul g))).const_mul (k * b)
    have h2 := ((hSI.const_mul b).sub (hE.const_mul k)).const_mul (k * (k + g))
    have h3 := ((hE.const_mul k).sub (hI.const_mul g)).const_mul (g ^ 2)
    exact hasDerivAt_congr ((h1.sub h2).add h3)
      (fun x => by simp only [f3, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
      (by simp only [f4, Pi.mul_apply]; ring)
  have hf4_d : ∀ t ∈ U, HasDerivAt f4 (f5 t) t := by
    intro t ht
    have hS := hS_d t ht
    have hE := hE_d t ht
    have hI := hI_d t ht
    have hSI := hS.mul hI
    have hSE := hS.mul hE
    have hEIS := (hE.mul hI).mul hS
    have hI2 := hI.pow 2
    have hI3 := hI.pow 3
    have hS2 := hS.pow 2
    have hI3S := hI3.mul hS
    have hI2S := hI2.mul hS
    have hIS2 := hI.mul hS2
    have h :=
      ((((((((((((((hEIS.const_mul (-3 * b ^ 2 * k ^ 2)).sub
        (hSE.const_mul (2 * b * g * k ^ 2))).sub
        (hSE.const_mul (2 * b * k ^ 3))).sub
        (hE.const_mul (g ^ 3 * k))).sub
        (hE.const_mul (g ^ 2 * k ^ 2))).sub
        (hE.const_mul (g * k ^ 3))).sub
        (hE.const_mul (k ^ 4))).add
        (hI3S.const_mul (b ^ 3 * k))).add
        (hI2S.const_mul (4 * b ^ 2 * g * k))).add
        (hI2S.const_mul (b ^ 2 * k ^ 2))).add
        (hIS2.const_mul (b ^ 2 * k ^ 2))).add
        (hSI.const_mul (3 * b * g ^ 2 * k))).add
        (hSI.const_mul (2 * b * g * k ^ 2))).add
        (hSI.const_mul (b * k ^ 3))).add
        (hI.const_mul (g ^ 4))
    exact hasDerivAt_congr h
      (fun x => by simp only [f4, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      (by simp only [f5, Pi.mul_apply, Pi.pow_apply]; ring)
  have hI2_eq : ∀ t ∈ U, deriv (deriv I) t = f2 t := fun t ht =>
    (hasDerivAt_deriv_of_eqOn hU hI_deriv ht (hf1_d t ht)).deriv
  have hI3_eq : ∀ t ∈ U, deriv (deriv (deriv I)) t = f3 t := fun t ht =>
    (hasDerivAt_deriv_of_eqOn hU hI2_eq ht (hf2_d t ht)).deriv
  have hI4_eq : ∀ t ∈ U, deriv (deriv (deriv (deriv I))) t = f4 t := fun t ht =>
    (hasDerivAt_deriv_of_eqOn hU hI3_eq ht (hf3_d t ht)).deriv
  have hI5_eq : ∀ t ∈ U, deriv (deriv (deriv (deriv (deriv I)))) t = f5 t := fun t ht =>
    (hasDerivAt_deriv_of_eqOn hU hI4_eq ht (hf4_d t ht)).deriv
  refine ⟨⟨hR0_deriv, ?_⟩, ?_⟩
  · intro t ht
    have hRt := hR_deriv t ht
    have hRdd := (hR_dd t ht).deriv
    have hIt : I t = deriv R t / g := by
      rw [hRt]; field_simp [hg.ne']
    refine ⟨hS_exp t ht, ?_, hIt, ?_⟩
    · rw [hRdd, hRt, ← hS_exp t ht]
      have hEt : E t = M - R t - S t - I t := by linarith [htot t ht]
      rw [hEt]; ring
    · rw [hRdd, hI_deriv t ht]
      constructor
      · intro h0; rw [h0, mul_zero]
      · intro h0; exact (mul_eq_zero.mp h0).resolve_left hg.ne'
  · intro t ht hSt hIt hI't hbslt
    have hEt_eq : k * E t = g * I t := sub_eq_zero.mp (by rwa [← hI_deriv t ht])
    have hI2_val : deriv (deriv I) t = curvature b k g (S t) (I t) := by
      rw [hI2_eq t ht]; dsimp [f2, curvature]
      have : k * (k + g) * E t = (k + g) * (k * E t) := by ring
      rw [this, hEt_eq]; ring
    have hI3_val : deriv (deriv (deriv I)) t = cubic b k g (S t) (I t) := by
      rw [hI3_eq t ht]; dsimp [f3, cubic, curvature]
      rw [hEt_eq]; ring
    refine ⟨hI2_val, hI3_val, ?_, ?_⟩
    · intro h3zero
      rw [hI3_val] at h3zero
      dsimp [cubic, curvature] at h3zero
      rw [hI5_eq t ht]
      exact poly_I5_neg b k g (S t) (I t) (E t) hb hk hSt hIt hbslt hEt_eq h3zero
    · have hI''_t : HasDerivAt (deriv I) (curvature b k g (S t) (I t)) t := by
        have h := hasDerivAt_deriv_of_eqOn hU hI_deriv ht (hf1_d t ht)
        have hf2_eq : f2 t = curvature b k g (S t) (I t) := by
          rw [← hI2_eq t ht, hI2_val]
        rwa [hf2_eq] at h
      exact taylor2_isLittleO hU ht (fun x hx => (hI_d x hx).differentiableAt) hI't hI''_t

end BioProblems.Proofs.SEIRPrevalencePeak
