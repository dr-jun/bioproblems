import BioProblems.Statements.ExogenousChemotaxisStability

/-!
# Clean-Room Proof: Exponential Energy Decay for Exogenous Bacterial Chemotaxis

Independent clean-room formalization of the energy-decay estimate (`arxiv-2101.07405`):
1. Differentiation under the integral sign via local compactness on `[t - 1, t + 1] × [0, 1]`.
2. Exact integration by parts eliminating all boundary and linear cross-diffusion terms using
   `W U = 1`, `W' = -V_x W`, `V'' = U V / D`, and zero Dirichlet boundary values.
3. Young's inequality absorption of small nonlinear terms (`s`), 1D Poincaré inequality on `[0, 1]`,
   and Grönwall monotonicity of `exp((m / K) t) E(t)`.
-/

namespace BioProblems.Proofs.ExogenousChemotaxisStability

open Set Filter MeasureTheory
open scoped Topology
open BioProblems.Statements.ExogenousChemotaxisStability

private lemma cont_slice {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous (g t) :=
  hg.comp (continuous_const.prodMk continuous_id)

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {d₁ d₂ t : ℝ}
    (hf : HasDerivAt f d₁ t) (hfg : ∀ x, f x = g x) (hd : d₁ = d₂) :
    HasDerivAt g d₂ t := by
  have : f = g := funext hfg
  subst this; subst hd; exact hf

private lemma pointwise_dissipation (D s m W V Vx U f fx fxx ft z zx zxx zt : ℝ)
    (hm : 0 < m) (hWlb : m ≤ W) (hDVlb : m ≤ D * V) (hUVlb : m ≤ U * V / 2)
    (hinv : W * U = 1)
    (hfeq : ft = fxx - Vx * fx - (U + s * fx) * (Vx * z + V * zx))
    (hzeq : V * zt = D * V * zxx + 2 * D * Vx * zx - V * fx * (1 + s * z))
    (hs1 : |s * W * f * V| ≤ m / 4)
    (hs2 : |s * W * f * Vx| ≤ m / 4)
    (hs3 : |s * V * fx| ≤ m / 4) :
    W * f * ft + V * z * zt ≤
      ((W * f * (fxx - Vx * fx) + W * fx ^ 2) +
        (z * (D * V * zxx + 2 * D * Vx * zx) + D * V * zx ^ 2 + (U * V / 2) * z ^ 2) -
        (Vx * f * z + V * fx * z + V * f * zx)) -
      (m / 2) * fx ^ 2 - (m / 2) * z ^ 2 := by
  have hid :
      W * f * ft + V * z * zt =
        ((W * f * (fxx - Vx * fx) + W * fx ^ 2) +
          (z * (D * V * zxx + 2 * D * Vx * zx) + D * V * zx ^ 2 + (U * V / 2) * z ^ 2) -
          (Vx * f * z + V * fx * z + V * f * zx)) -
        W * fx ^ 2 - D * V * zx ^ 2 - (U * V / 2) * z ^ 2 -
        (s * W * f * Vx) * (fx * z) -
        (s * W * f * V) * (fx * zx) -
        (s * V * fx) * z ^ 2 := by
    rw [hfeq]
    have hVz : V * z * zt = z * (V * zt) := by ring
    rw [hVz, hzeq]
    have hWU : W * f * (U * (Vx * z + V * zx)) = (W * U) * (f * (Vx * z + V * zx)) := by ring
    rw [mul_sub, mul_sub, add_mul, mul_add, hWU, hinv, one_mul]
    ring
  rw [hid]
  have hy1 : -((s * W * f * Vx) * (fx * z)) ≤ (m / 8) * (fx ^ 2 + z ^ 2) := by
    have habs : |-(s * W * f * Vx * (fx * z))| ≤ (m / 4) * |fx * z| := by
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
    have hsq : |fx * z| ≤ (fx ^ 2 + z ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|fx| - |z|), sq_abs fx, sq_abs z]
    have hle := (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hsq (by linarith)))
    linarith
  have hy2 : -((s * W * f * V) * (fx * zx)) ≤ (m / 8) * (fx ^ 2 + zx ^ 2) := by
    have habs : |-(s * W * f * V * (fx * zx))| ≤ (m / 4) * |fx * zx| := by
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
    have hsq : |fx * zx| ≤ (fx ^ 2 + zx ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|fx| - |zx|), sq_abs fx, sq_abs zx]
    have hle := (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hsq (by linarith)))
    linarith
  have hy3 : -((s * V * fx) * z ^ 2) ≤ (m / 4) * z ^ 2 := by
    have hle : -(s * V * fx) ≤ m / 4 := by linarith [(abs_le.mp hs3).1]
    nlinarith [sq_nonneg z]
  nlinarith [sq_nonneg fx, sq_nonneg zx, sq_nonneg z]

private lemma poincare_unit {f fx : ℝ → ℝ} (hfx : Continuous fx)
    (hderiv : ∀ x ∈ I, HasDerivAt f (fx x) x) (h0 : f 0 = 0) :
    ∫ x in (0 : ℝ)..1, (f x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (fx x) ^ 2 := by
  set A : ℝ := ∫ y in (0 : ℝ)..1, |fx y|
  set B : ℝ := ∫ y in (0 : ℝ)..1, (fx y) ^ 2
  have hsq_nonneg : 0 ≤ ∫ y in (0 : ℝ)..1, (|fx y| - A) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun y _ => sq_nonneg _)
  have hcs : A ^ 2 ≤ B := by
    have hcont1 : IntervalIntegrable (fun y => (fx y) ^ 2) volume 0 1 :=
      (hfx.pow 2).intervalIntegrable 0 1
    have hcont2 : IntervalIntegrable (fun y => 2 * A * |fx y|) volume 0 1 :=
      (continuous_const.mul hfx.abs).intervalIntegrable 0 1
    have hcont3 : IntervalIntegrable (fun _ : ℝ => A ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hexpand :
        (∫ y in (0 : ℝ)..1, (|fx y| - A) ^ 2) =
        (∫ y in (0 : ℝ)..1, (fx y) ^ 2) - (∫ y in (0 : ℝ)..1, 2 * A * |fx y|) +
          (∫ _y in (0 : ℝ)..1, A ^ 2) := by
      have hpt : (fun y => (|fx y| - A) ^ 2) =
          (fun y => (fx y) ^ 2 - 2 * A * |fx y| + A ^ 2) := by
        funext y; rw [sub_sq, sq_abs]; ring
      rw [hpt, intervalIntegral.integral_add (hcont1.sub hcont2) hcont3,
        intervalIntegral.integral_sub hcont1 hcont2]
    rw [hexpand, intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hsq_nonneg
    simp only [sub_zero, smul_eq_mul, one_mul] at hsq_nonneg
    change 0 ≤ B - 2 * A * A + A ^ 2 at hsq_nonneg
    nlinarith
  have hpoint : ∀ x ∈ I, (f x) ^ 2 ≤ B := by
    intro x hx
    have hftc : ∫ y in (0 : ℝ)..x, fx y = f x - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => hderiv y ⟨by linarith [(Set.uIcc_of_le hx.1 ▸ hy).1],
          by linarith [(Set.uIcc_of_le hx.1 ▸ hy).2, hx.2]⟩)
        (hfx.intervalIntegrable 0 x)
    rw [h0, sub_zero] at hftc
    have habs : |f x| ≤ A := by
      rw [← hftc]
      have h1 : |∫ y in (0 : ℝ)..x, fx y| ≤ ∫ y in (0 : ℝ)..x, |fx y| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
      have h2 : ∫ y in (0 : ℝ)..x, |fx y| ≤ ∫ y in (0 : ℝ)..1, |fx y| := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hfx.abs.intervalIntegrable (μ := volume) 0 x)
          (hfx.abs.intervalIntegrable (μ := volume) x 1)
        have htail : 0 ≤ ∫ y in x..1, |fx y| :=
          intervalIntegral.integral_nonneg hx.2 (fun y _ => abs_nonneg _)
        linarith
      exact h1.trans h2
    have hA_nonneg : 0 ≤ A :=
      intervalIntegral.integral_nonneg zero_le_one (fun y _ => abs_nonneg _)
    calc (f x) ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ A ^ 2 := sq_le_sq' (by linarith [abs_nonneg (f x)]) habs
      _ ≤ B := hcs
  have hcf : ContinuousOn f I := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hle := intervalIntegral.integral_mono_on zero_le_one
    ((hcf.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (continuous_const.intervalIntegrable 0 1)
    hpoint
  simpa using hle

private lemma hasDerivAt_energy {D : ℝ} (p : Profile D) (f z : Perturbation) (t : ℝ) :
    HasDerivAt (energy p f z)
      (∫ x in (0 : ℝ)..1, p.W x * f.val t x * f.dt t x + p.V x * z.val t x * z.dt t x) t := by
  let F : ℝ → ℝ → ℝ := fun s x => (p.W x * f.val s x ^ 2 + p.V x * z.val s x ^ 2) / 2
  let F' : ℝ → ℝ → ℝ := fun s x => p.W x * f.val s x * f.dt s x + p.V x * z.val s x * z.dt s x
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hW : Continuous (fun q : ℝ × ℝ => p.W q.2) := p.wCont.comp continuous_snd
    have hV : Continuous (fun q : ℝ × ℝ => p.V q.2) := p.vCont.comp continuous_snd
    exact ((hW.mul f.c).mul f.ct).add ((hV.mul z.c).mul z.ct)
  have hcomp : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc 0 1)) :=
    Filter.Eventually.of_forall fun s =>
      (((p.wCont.mul ((cont_slice f.c s).pow 2)).add
        (p.vCont.mul ((cont_slice z.c s).pow 2))).div_const 2).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F t) volume 0 1 :=
    (((p.wCont.mul ((cont_slice f.c t).pow 2)).add
      (p.vCont.mul ((cont_slice z.c t).pow 2))).div_const 2).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.uIoc 0 1)) :=
    (((p.wCont.mul (cont_slice f.c t)).mul (cont_slice f.ct t)).add
      ((p.vCont.mul (cont_slice z.c t)).mul (cont_slice z.ct t))).aestronglyMeasurable
  have hbound_int : IntervalIntegrable (fun _ : ℝ => max C 0) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 1 → ∀ s ∈ Metric.ball t 1, ‖F' s x‖ ≤ max C 0 := by
    refine Filter.Eventually.of_forall fun x hx s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hs_mem : s ∈ Set.Icc (t - 1) (t + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith, by linarith⟩
    exact (hC (s, x) ⟨hs_mem, ⟨hx.1.le, hx.2⟩⟩).trans (le_max_left _ _)
  have hdiff : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 1 → ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun r => F r x) (F' s x) s := by
    refine Filter.Eventually.of_forall fun x hx s _ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hxI : x ∈ I := ⟨hx.1.le, hx.2⟩
    have hf2 : HasDerivAt (fun r => f.val r x ^ 2) (2 * f.val s x ^ 1 * f.dt s x) s :=
      (f.timeD s x hxI).pow 2
    have hz2 : HasDerivAt (fun r => z.val r x ^ 2) (2 * z.val s x ^ 1 * z.dt s x) s :=
      (z.timeD s x hxI).pow 2
    have hsum := ((hf2.const_mul (p.W x)).add (hz2.const_mul (p.V x))).div_const 2
    exact hasDerivAt_congr hsum (fun _ => by simp only [F, Pi.add_apply]) (by dsimp [F']; ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t zero_lt_one) hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

theorem solution_main : Target := by
  intro D T s m K p f z hD hm hK hweights hboundary heq hsmall t ht
  have hEd_le : ∀ τ ∈ Set.Icc 0 T,
      (∫ x in (0 : ℝ)..1, p.W x * f.val τ x * f.dt τ x + p.V x * z.val τ x * z.dt τ x) ≤
        -(m / K) * energy p f z τ := by
    intro τ hτ
    let B : ℝ → ℝ := fun x =>
      p.W x * f.val τ x * f.dx τ x +
      (D * p.V x * z.val τ x * z.dx τ x + D * p.Vx x * z.val τ x ^ 2 / 2) -
      p.V x * f.val τ x * z.val τ x
    let B' : ℝ → ℝ := fun x =>
      (p.W x * f.val τ x * (f.dxx τ x - p.Vx x * f.dx τ x) + p.W x * f.dx τ x ^ 2) +
      (z.val τ x * (D * p.V x * z.dxx τ x + 2 * D * p.Vx x * z.dx τ x) +
        D * p.V x * z.dx τ x ^ 2 + (p.U x * p.V x / 2) * z.val τ x ^ 2) -
      (p.Vx x * f.val τ x * z.val τ x + p.V x * f.dx τ x * z.val τ x +
        p.V x * f.val τ x * z.dx τ x)
    have hB_deriv : ∀ x ∈ I, HasDerivAt B (B' x) x := by
      intro x hx
      have h1 := ((p.weightD x hx).mul (f.spaceD τ x hx)).mul (f.spaceDD τ x hx)
      have h2a := (((p.signalD x hx).const_mul D).mul (z.spaceD τ x hx)).mul (z.spaceDD τ x hx)
      have h2b := (((p.signalDD x hx).const_mul D).mul ((z.spaceD τ x hx).pow 2)).div_const 2
      have h3 := ((p.signalD x hx).mul (f.spaceD τ x hx)).mul (z.spaceD τ x hx)
      exact hasDerivAt_congr ((h1.add (h2a.add h2b)).sub h3)
        (fun y => by simp only [B, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply])
        (by
          simp only [B', Pi.mul_apply, Pi.pow_apply]
          have hDne : D ≠ 0 := hD.ne'
          field_simp [hDne]
          ring)
    have hB'_cont : Continuous B' := by
      have hfc := cont_slice f.c τ
      have hfxc := cont_slice f.cx τ
      have hfxxc := cont_slice f.cxx τ
      have hzc := cont_slice z.c τ
      have hzxc := cont_slice z.cx τ
      have hzxxc := cont_slice z.cxx τ
      have hc1 : Continuous (fun x => p.W x * f.val τ x * (f.dxx τ x - p.Vx x * f.dx τ x) + p.W x * f.dx τ x ^ 2) :=
        ((p.wCont.mul hfc).mul (hfxxc.sub (p.vxCont.mul hfxc))).add (p.wCont.mul (hfxc.pow 2))
      have hc2 : Continuous (fun x => z.val τ x * (D * p.V x * z.dxx τ x + 2 * D * p.Vx x * z.dx τ x) +
          D * p.V x * z.dx τ x ^ 2 + (p.U x * p.V x / 2) * z.val τ x ^ 2) :=
        ((hzc.mul (((continuous_const.mul p.vCont).mul hzxxc).add
            ((continuous_const.mul p.vxCont).mul hzxc))).add
          ((continuous_const.mul p.vCont).mul (hzxc.pow 2))).add
          (((p.uCont.mul p.vCont).div_const 2).mul (hzc.pow 2))
      have hc3 : Continuous (fun x => p.Vx x * f.val τ x * z.val τ x + p.V x * f.dx τ x * z.val τ x +
          p.V x * f.val τ x * z.dx τ x) :=
        (((p.vxCont.mul hfc).mul hzc).add ((p.vCont.mul hfxc).mul hzc)).add
          ((p.vCont.mul hfc).mul hzxc)
      exact (hc1.add hc2).sub hc3
    have hB_int : ∫ x in (0 : ℝ)..1, B' x = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hB_deriv x (by rwa [Set.uIcc_of_le zero_le_one] at hx))
        (hB'_cont.intervalIntegrable 0 1)
      obtain ⟨hf0, hf1, hz0, hz1⟩ := hboundary τ hτ
      have hB0 : B 0 = 0 := by simp [B, hf0, hz0]
      have hB1 : B 1 = 0 := by simp [B, hf1, hz1]
      rw [hftc, hB1, hB0, sub_self]
    have hpt : ∀ x ∈ I,
        p.W x * f.val τ x * f.dt τ x + p.V x * z.val τ x * z.dt τ x ≤
          B' x - (m / 2) * f.dx τ x ^ 2 - (m / 2) * z.val τ x ^ 2 := by
      intro x hx
      obtain ⟨hWlb, hDVlb, hUVlb, _, _⟩ := hweights x hx
      obtain ⟨hfeq, hzeq⟩ := heq τ hτ x hx
      obtain ⟨hs1, hs2, hs3⟩ := hsmall τ hτ x hx
      exact pointwise_dissipation D s m (p.W x) (p.V x) (p.Vx x) (p.U x)
        (f.val τ x) (f.dx τ x) (f.dxx τ x) (f.dt τ x)
        (z.val τ x) (z.dx τ x) (z.dxx τ x) (z.dt τ x)
        hm hWlb hDVlb hUVlb (p.inverse x hx) hfeq hzeq hs1 hs2 hs3
    have hcontL : Continuous (fun x => p.W x * f.val τ x * f.dt τ x + p.V x * z.val τ x * z.dt τ x) :=
      ((p.wCont.mul (cont_slice f.c τ)).mul (cont_slice f.ct τ)).add
        ((p.vCont.mul (cont_slice z.c τ)).mul (cont_slice z.ct τ))
    have hcontFx : Continuous (fun x => f.dx τ x ^ 2) := (cont_slice f.cx τ).pow 2
    have hcontZ : Continuous (fun x => z.val τ x ^ 2) := (cont_slice z.c τ).pow 2
    have hcontF : Continuous (fun x => f.val τ x ^ 2) := (cont_slice f.c τ).pow 2
    have hint_le :
        (∫ x in (0 : ℝ)..1, p.W x * f.val τ x * f.dt τ x + p.V x * z.val τ x * z.dt τ x) ≤
          ∫ x in (0 : ℝ)..1, (B' x - (m / 2) * f.dx τ x ^ 2 - (m / 2) * z.val τ x ^ 2) :=
      intervalIntegral.integral_mono_on zero_le_one (hcontL.intervalIntegrable 0 1)
        (((hB'_cont.sub (continuous_const.mul hcontFx)).sub
          (continuous_const.mul hcontZ)).intervalIntegrable 0 1) hpt
    have hsplit :
        (∫ x in (0 : ℝ)..1, (B' x - (m / 2) * f.dx τ x ^ 2 - (m / 2) * z.val τ x ^ 2)) =
          -(m / 2) * (∫ x in (0 : ℝ)..1, f.dx τ x ^ 2) -
          (m / 2) * (∫ x in (0 : ℝ)..1, z.val τ x ^ 2) := by
      have hiB : IntervalIntegrable B' volume 0 1 := hB'_cont.intervalIntegrable 0 1
      have hiFx : IntervalIntegrable (fun x => (m / 2) * f.dx τ x ^ 2) volume 0 1 :=
        (continuous_const.mul hcontFx).intervalIntegrable 0 1
      have hiZ : IntervalIntegrable (fun x => (m / 2) * z.val τ x ^ 2) volume 0 1 :=
        (continuous_const.mul hcontZ).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (hiB.sub hiFx) hiZ,
          intervalIntegral.integral_sub hiB hiFx,
          hB_int, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    have hpoin : (∫ x in (0 : ℝ)..1, f.val τ x ^ 2) ≤ ∫ x in (0 : ℝ)..1, f.dx τ x ^ 2 :=
      poincare_unit (cont_slice f.cx τ) (fun x hx => f.spaceD τ x hx) (hboundary τ hτ).1
    have hE_ub : energy p f z τ ≤
        (K / 2) * ((∫ x in (0 : ℝ)..1, f.val τ x ^ 2) + ∫ x in (0 : ℝ)..1, z.val τ x ^ 2) := by
      have hptE : ∀ x ∈ I,
          (p.W x * f.val τ x ^ 2 + p.V x * z.val τ x ^ 2) / 2 ≤
            (K / 2) * (f.val τ x ^ 2 + z.val τ x ^ 2) := by
        intro x hx
        obtain ⟨_, _, _, hWub, hVub⟩ := hweights x hx
        nlinarith [sq_nonneg (f.val τ x), sq_nonneg (z.val τ x)]
      have hiF : IntervalIntegrable (fun x => f.val τ x ^ 2) volume 0 1 := hcontF.intervalIntegrable 0 1
      have hiZ2 : IntervalIntegrable (fun x => z.val τ x ^ 2) volume 0 1 := hcontZ.intervalIntegrable 0 1
      have hiE : IntervalIntegrable (fun x => (p.W x * f.val τ x ^ 2 + p.V x * z.val τ x ^ 2) / 2) volume 0 1 :=
        (((p.wCont.mul hcontF).add (p.vCont.mul hcontZ)).div_const 2).intervalIntegrable 0 1
      have hmono : energy p f z τ ≤ ∫ x in (0 : ℝ)..1, (K / 2) * (f.val τ x ^ 2 + z.val τ x ^ 2) :=
        intervalIntegral.integral_mono_on zero_le_one hiE ((hiF.add hiZ2).const_mul (K / 2)) hptE
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiF hiZ2] at hmono
      exact hmono
    have hK_pos : 0 < K := hK
    have h1 : -(m / 2) * (∫ x in (0 : ℝ)..1, f.dx τ x ^ 2) -
        (m / 2) * (∫ x in (0 : ℝ)..1, z.val τ x ^ 2) ≤
        -(m / 2) * ((∫ x in (0 : ℝ)..1, f.val τ x ^ 2) + ∫ x in (0 : ℝ)..1, z.val τ x ^ 2) := by
      nlinarith
    have h2 : -(m / 2) * ((∫ x in (0 : ℝ)..1, f.val τ x ^ 2) + ∫ x in (0 : ℝ)..1, z.val τ x ^ 2) ≤
        -(m / K) * energy p f z τ := by
      have hmul : (m / K) * energy p f z τ ≤
          (m / K) * ((K / 2) * ((∫ x in (0 : ℝ)..1, f.val τ x ^ 2) + ∫ x in (0 : ℝ)..1, z.val τ x ^ 2)) :=
        mul_le_mul_of_nonneg_left hE_ub (div_nonneg hm.le hK.le)
      have hsimp : (m / K) * ((K / 2) * ((∫ x in (0 : ℝ)..1, f.val τ x ^ 2) + ∫ x in (0 : ℝ)..1, z.val τ x ^ 2)) =
          (m / 2) * ((∫ x in (0 : ℝ)..1, f.val τ x ^ 2) + ∫ x in (0 : ℝ)..1, z.val τ x ^ 2) := by
        field_simp [hK_pos.ne']
      linarith
    exact hint_le.trans (by rw [hsplit]; exact h1.trans h2)
  let G : ℝ → ℝ := fun τ => Real.exp ((m / K) * τ) * energy p f z τ
  have hG_deriv : ∀ τ, HasDerivAt G
      (Real.exp ((m / K) * τ) * ((m / K) * energy p f z τ +
        ∫ x in (0 : ℝ)..1, p.W x * f.val τ x * f.dt τ x + p.V x * z.val τ x * z.dt τ x)) τ := by
    intro τ
    have hexp_lin : HasDerivAt (fun r : ℝ => (m / K) * r) (m / K) τ := by
      simpa using (hasDerivAt_id' τ).const_mul (m / K)
    have hexp : HasDerivAt (fun r => Real.exp ((m / K) * r))
        (Real.exp ((m / K) * τ) * (m / K)) τ :=
      (Real.hasDerivAt_exp ((m / K) * τ)).comp τ hexp_lin
    exact hasDerivAt_congr (hexp.mul (hasDerivAt_energy p f z τ))
      (fun _ => by simp only [G, Pi.mul_apply]) (by ring)
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun τ _ => (hG_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hG_deriv τ).differentiableAt.differentiableWithinAt) ?_
    intro τ hτ
    rw [(hG_deriv τ).deriv]
    have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hEd_le τ hτ'])
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hGt_le : G t ≤ G 0 := hG_anti h0T ht ht.1
  dsimp [G] at hGt_le
  rw [mul_zero, Real.exp_zero, one_mul] at hGt_le
  calc energy p f z t
      = Real.exp (-(m / K) * t) * (Real.exp ((m / K) * t) * energy p f z t) := by
          rw [← mul_assoc, ← Real.exp_add]
          have : -(m / K) * t + (m / K) * t = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(m / K) * t) * energy p f z 0 :=
        mul_le_mul_of_nonneg_left hGt_le (Real.exp_pos _).le

end BioProblems.Proofs.ExogenousChemotaxisStability
