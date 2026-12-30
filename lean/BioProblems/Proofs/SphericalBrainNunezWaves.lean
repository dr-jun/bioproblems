import BioProblems.Statements.SphericalBrainNunezWaves

/-!
# Proofs for Standing and Travelling Waves in a Spherical Brain Model: The Nunez Model Revisited

Complete machine-checked Lean 4 proofs for Sid Visser, Rachel Nicks, Olivier Faugeras,
and Stephen Coombes (2017), *Physica D: Nonlinear Phenomena* 349: 27–45
(DOI:10.1016/j.physd.2017.02.017, PMC5421190, PMID:28626276).
-/

namespace BioProblems.SphericalBrainNunezWaves

/-! ## Theorem 1: Sigmoid firing rate, spherical kernels, and Lemmas 2–4 audit -/

private lemma sigmoidBase_pos (β δ u : ℝ) : 0 < sigmoidBase β δ u := by
  unfold sigmoidBase
  positivity

private lemma sigmoidBase_lt_one (β δ u : ℝ) : sigmoidBase β δ u < 1 := by
  unfold sigmoidBase
  have he : 0 < Real.exp (-β * (u - δ)) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

private lemma hasDerivAt_sigmoidBase (β δ u : ℝ) :
    HasDerivAt (sigmoidBase β δ)
      (β * sigmoidBase β δ u * (1 - sigmoidBase β δ u)) u := by
  unfold sigmoidBase
  have h1 : HasDerivAt (fun x : ℝ => -β * (x - δ)) (-β) u := by
    have hsub : HasDerivAt (fun x : ℝ => x - δ) 1 u := (hasDerivAt_id u).sub_const δ
    simpa using hsub.const_mul (-β)
  have h2 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-β * (x - δ)))
      (Real.exp (-β * (u - δ)) * (-β)) u :=
    (h1.exp).const_add 1
  have hden : 1 + Real.exp (-β * (u - δ)) ≠ 0 := by positivity
  have h3 := (hasDerivAt_const u (1 : ℝ)).div h2 hden
  refine h3.congr_deriv ?_
  field_simp [hden]
  ring

private lemma hasDerivAt_sigmoidRate (α β δ u : ℝ) :
    HasDerivAt (sigmoidRate α β δ) (sigmoidDeriv1 α β δ u) u := by
  have heq : sigmoidRate α β δ = fun x => α * sigmoidBase β δ x := by
    ext x; unfold sigmoidRate sigmoidBase; ring
  rw [heq]
  have h := (hasDerivAt_sigmoidBase β δ u).const_mul α
  refine h.congr_deriv ?_
  unfold sigmoidDeriv1
  ring

private lemma hasDerivAt_sigmoidDeriv1 (α β δ u : ℝ) :
    HasDerivAt (sigmoidDeriv1 α β δ) (sigmoidDeriv2 α β δ u) u := by
  have heq : sigmoidDeriv1 α β δ =
      fun x => α * β * (sigmoidBase β δ x * (1 - sigmoidBase β δ x)) := by
    ext x; unfold sigmoidDeriv1; ring
  rw [heq]
  have hs := hasDerivAt_sigmoidBase β δ u
  have hprod := hs.mul ((hasDerivAt_const u (1 : ℝ)).sub hs)
  have h := hprod.const_mul (α * β)
  refine h.congr_deriv ?_
  unfold sigmoidDeriv2
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  ring

private lemma hasDerivAt_sigmoidDeriv2 (α β δ u : ℝ) :
    HasDerivAt (sigmoidDeriv2 α β δ) (sigmoidDeriv3 α β δ u) u := by
  have heq : sigmoidDeriv2 α β δ =
      fun x => α * β ^ 2 * (sigmoidBase β δ x * (1 - sigmoidBase β δ x) *
        (1 - 2 * sigmoidBase β δ x)) := by
    ext x; unfold sigmoidDeriv2; ring
  rw [heq]
  have hs := hasDerivAt_sigmoidBase β δ u
  have h1 := hs.mul ((hasDerivAt_const u (1 : ℝ)).sub hs)
  have h2 := h1.mul ((hasDerivAt_const u (1 : ℝ)).sub (hs.const_mul 2))
  have h := h2.const_mul (α * β ^ 2)
  refine h.congr_deriv ?_
  unfold sigmoidDeriv3
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  ring

private lemma sigmoidRate_lipschitz {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (u v : ℝ) :
    |sigmoidRate α β δ u - sigmoidRate α β δ v| ≤ (α * β / 4) * |u - v| := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (sigmoidRate α β δ) (sigmoidDeriv1 α β δ) huv
      (fun x _ => (hasDerivAt_sigmoidRate α β δ x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_sigmoidRate α β δ x)
    have hdiff : sigmoidRate α β δ v - sigmoidRate α β δ u = sigmoidDeriv1 α β δ c * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
      exact ((eq_div_iff hne).mp hc).symm
    have hsc := sigmoidBase_pos β δ c
    have hsc1 := sigmoidBase_lt_one β δ c
    have hd_pos : 0 < sigmoidDeriv1 α β δ c := by
      unfold sigmoidDeriv1; positivity
    have hd_le : sigmoidDeriv1 α β δ c ≤ α * β / 4 := by
      unfold sigmoidDeriv1
      have hq : sigmoidBase β δ c * (1 - sigmoidBase β δ c) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (sigmoidBase β δ c - 1 / 2)]
      nlinarith [mul_pos hα hβ]
    rw [abs_sub_comm, hdiff, abs_mul, abs_of_pos hd_pos, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (sigmoidRate α β δ) (sigmoidDeriv1 α β δ) hvu
      (fun x _ => (hasDerivAt_sigmoidRate α β δ x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_sigmoidRate α β δ x)
    have hdiff : sigmoidRate α β δ u - sigmoidRate α β δ v = sigmoidDeriv1 α β δ c * (u - v) := by
      have hne : u - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hvu)
      exact ((eq_div_iff hne).mp hc).symm
    have hsc := sigmoidBase_pos β δ c
    have hsc1 := sigmoidBase_lt_one β δ c
    have hd_pos : 0 < sigmoidDeriv1 α β δ c := by
      unfold sigmoidDeriv1; positivity
    have hd_le : sigmoidDeriv1 α β δ c ≤ α * β / 4 := by
      unfold sigmoidDeriv1
      have hq : sigmoidBase β δ c * (1 - sigmoidBase β δ c) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (sigmoidBase β δ c - 1 / 2)]
      nlinarith [mul_pos hα hβ]
    rw [hdiff, abs_mul, abs_of_pos hd_pos]
    exact mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)

private lemma arccos_half_holder_aux {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbpi : b ≤ Real.pi) :
    b - a ≤ (Real.pi / Real.sqrt 2) * Real.sqrt (Real.cos a - Real.cos b) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd0 : 0 ≤ (b - a) / 2 := by linarith
  have hdpi : (b - a) / 2 ≤ Real.pi / 2 := by linarith
  have hm_ge : (b - a) / 2 ≤ (b + a) / 2 := by linarith
  have hm_le : (b + a) / 2 ≤ Real.pi - (b - a) / 2 := by linarith
  have hsin_d_le_m : Real.sin ((b - a) / 2) ≤ Real.sin ((b + a) / 2) := by
    by_cases hm : (b + a) / 2 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hm hm_ge
    · push Not at hm
      rw [← Real.sin_pi_sub ((b + a) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_d_ge : (2 / Real.pi) * ((b - a) / 2) ≤ Real.sin ((b - a) / 2) :=
    Real.mul_le_sin hd0 hdpi
  have hsin_d_nonneg : 0 ≤ Real.sin ((b - a) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith)
  have hcos_sub : Real.cos a - Real.cos b = 2 * Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2) := by
    rw [Real.cos_sub_cos]
    have h1 : (a + b) / 2 = (b + a) / 2 := by ring
    have h2 : (a - b) / 2 = -((b - a) / 2) := by ring
    rw [h1, h2, Real.sin_neg]
    ring
  have hsq : (2 / Real.pi ^ 2) * (b - a) ^ 2 ≤ Real.cos a - Real.cos b := by
    rw [hcos_sub]
    have h1 : 2 * Real.sin ((b - a) / 2) ^ 2 ≤ 2 * Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2) := by
      nlinarith
    have h2 : ((2 / Real.pi) * ((b - a) / 2)) ^ 2 ≤ Real.sin ((b - a) / 2) ^ 2 := by
      nlinarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpi.le) hd0]
    have h3 : 2 * ((2 / Real.pi) * ((b - a) / 2)) ^ 2 = (2 / Real.pi ^ 2) * (b - a) ^ 2 := by
      field_simp [hpi.ne']
    linarith
  have hba_sq : (b - a) ^ 2 ≤ (Real.pi ^ 2 / 2) * (Real.cos a - Real.cos b) := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
    have hsimp : (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * (b - a) ^ 2) = (b - a) ^ 2 := by
      field_simp [hpi.ne']
    linarith
  have hsqrt := Real.sqrt_le_sqrt hba_sq
  rw [Real.sqrt_sq (by linarith : 0 ≤ b - a),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2),
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.pi ^ 2),
      Real.sqrt_sq hpi.le] at hsqrt
  exact hsqrt

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h2
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [h]
  have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith

private lemma one_sub_cos_rpow_le {θ α : ℝ} (hθ0 : 0 < θ) (hα0 : 0 < α) :
    |Real.cos θ - 1| ^ α ≤ θ ^ (2 * α) := by
  have h1 : |Real.cos θ - 1| = 1 - Real.cos θ := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one θ])]
    ring
  rw [h1]
  have hle : 1 - Real.cos θ ≤ θ ^ 2 := by
    linarith [one_sub_cos_le_half_sq θ, sq_nonneg θ]
  calc (1 - Real.cos θ) ^ α ≤ (θ ^ 2) ^ α :=
        Real.rpow_le_rpow (by linarith [Real.cos_le_one θ]) hle hα0.le
    _ = θ ^ (2 * α) := by
        rw [← Real.rpow_natCast θ 2, ← Real.rpow_mul hθ0.le]
        norm_num

private lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t - 1 + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hsq := (hasDerivAt_pow 2 t).div_const 2
        refine hsq.congr_deriv ?_; ring
      exact ha.add hb
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ => ?_)
    rw [(hg_deriv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at hgx hg0
  linarith

private lemma exp_le_quad_on_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  let h : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
  let hp : ℝ → ℝ := fun t => 1 + 2 * t - Real.exp t
  have h_deriv : ∀ t : ℝ, HasDerivAt h (hp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2) (1 + 2 * t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ha.add hb
    exact h1.sub (Real.hasDerivAt_exp t)
  have hp_deriv : ∀ t : ℝ, HasDerivAt hp (2 - Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    exact h1.sub (Real.hasDerivAt_exp t)
  have hp_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ hp t := by
    have hmono_p : MonotoneOn hp (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t _ => (hp_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hp_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [(hp_deriv t).deriv]
      rw [interior_Icc] at ht
      have hle : Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr ht.2.le
      linarith
    intro t ht
    have h0 : hp 0 = 0 := by simp [hp]
    have := hmono_p ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith
  have hmono_h : MonotoneOn h (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ => (h_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (h_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [(h_deriv t).deriv]
    exact hp_nonneg t (interior_subset ht)
  have hh0 : h 0 = 0 := by simp [h]
  have hhx := hmono_h ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  dsimp [h] at hhx hh0
  linarith

private lemma choose_small_theta {α A B C : ℝ} (hα : (1 / 2 : ℝ) < α)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (δmax : ℝ) (hδ : 0 < δmax) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ δmax ∧ θ ≤ Real.pi / 2 ∧
      B * θ ^ 2 + C * θ ^ (2 * α) < A * θ := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hB1 : 0 < B + 1 := by linarith
  let θ₁ : ℝ := A / (4 * (B + 1))
  let θ₂ : ℝ := (A / (4 * (C + 1))) ^ (1 / (2 * α - 1))
  let θ : ℝ := min (min δmax 1) (min θ₁ θ₂)
  have hθ₁ : 0 < θ₁ := by positivity
  have hθ₂ : 0 < θ₂ := by positivity
  have hθ_pos : 0 < θ := lt_min (lt_min hδ zero_lt_one) (lt_min hθ₁ hθ₂)
  have hθ_le_δ : θ ≤ δmax := le_trans (min_le_left _ _) (min_le_left _ _)
  have hθ_le_1 : θ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hθ_le_1' : θ ≤ Real.pi / 2 := le_trans hθ_le_1 (by linarith [Real.pi_gt_three])
  have hθ_le_θ₁ : θ ≤ θ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ_le_θ₂ : θ ≤ θ₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBterm : B * θ ^ 2 ≤ (A / 4) * θ := by
    have hB1' : B * θ ≤ (B + 1) * θ₁ := by nlinarith
    have hB2 : (B + 1) * θ₁ = A / 4 := by
      dsimp [θ₁]; field_simp [hB1.ne']
    nlinarith
  have hCterm : C * θ ^ (2 * α) < (A / 4) * θ := by
    have hpow : θ ^ (2 * α - 1) ≤ A / (4 * (C + 1)) := by
      calc θ ^ (2 * α - 1) ≤ θ₂ ^ (2 * α - 1) :=
            Real.rpow_le_rpow hθ_pos.le hθ_le_θ₂ h2α.le
        _ = A / (4 * (C + 1)) := by
            dsimp [θ₂]
            rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ A / (4 * (C + 1)))]
            have h1 : 1 / (2 * α - 1) * (2 * α - 1) = 1 := by field_simp [h2α.ne']
            rw [h1, Real.rpow_one]
    have hsplit : θ ^ (2 * α) = θ ^ (2 * α - 1) * θ := by
      conv_rhs => arg 2; rw [← Real.rpow_one θ]
      rw [← Real.rpow_add hθ_pos]
      congr 1; ring
    rw [hsplit]
    have hC1 : C * θ ^ (2 * α - 1) < (C + 1) * (A / (4 * (C + 1))) := by
      have hpos : 0 < θ ^ (2 * α - 1) := Real.rpow_pos_of_pos hθ_pos _
      calc C * θ ^ (2 * α - 1) < (C + 1) * θ ^ (2 * α - 1) := by nlinarith
        _ ≤ (C + 1) * (A / (4 * (C + 1))) :=
            mul_le_mul_of_nonneg_left hpow (by linarith)
    have hC2 : (C + 1) * (A / (4 * (C + 1))) = A / 4 := by
      field_simp [(by linarith : C + 1 ≠ 0)]
    rw [hC2] at hC1
    nlinarith
  exact ⟨θ, hθ_pos, hθ_le_δ, hθ_le_1', by nlinarith⟩

private lemma exp_neg_div_lipschitz {σ d₁ d₂ : ℝ} (hσ : 0 < σ) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    |Real.exp (-d₁ / σ) - Real.exp (-d₂ / σ)| ≤ (1 / σ) * |d₁ - d₂| := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => Real.exp (-x / σ)) (-(1 / σ) * Real.exp (-t / σ)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -x / σ) (-(1 / σ)) t := by
      have ha : HasDerivAt (fun x : ℝ => -x) (-1) t := hasDerivAt_neg t
      simpa [neg_div] using ha.div_const σ
    have h2 := h1.exp
    refine h2.congr_deriv ?_; ring
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => Real.exp (-x / σ))
      (fun t => -(1 / σ) * Real.exp (-t / σ)) hlt
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => hderiv x)
    have hdiff : Real.exp (-d₂ / σ) - Real.exp (-d₁ / σ) =
        (-(1 / σ) * Real.exp (-c / σ)) * (d₂ - d₁) := by
      exact ((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hslope).symm
    have hexp_le : Real.exp (-c / σ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hc.1, hd₁]) hσ.le
    rw [abs_sub_comm, hdiff, abs_mul, abs_mul, abs_neg,
        abs_of_pos (one_div_pos.mpr hσ), abs_of_pos (Real.exp_pos _), abs_sub_comm]
    have hmul : 1 / σ * Real.exp (-c / σ) ≤ 1 / σ := by nlinarith [one_div_pos.mpr hσ]
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => Real.exp (-x / σ))
      (fun t => -(1 / σ) * Real.exp (-t / σ)) hgt
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => hderiv x)
    have hdiff : Real.exp (-d₁ / σ) - Real.exp (-d₂ / σ) =
        (-(1 / σ) * Real.exp (-c / σ)) * (d₁ - d₂) := by
      exact ((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hslope).symm
    have hexp_le : Real.exp (-c / σ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hc.1, hd₂]) hσ.le
    rw [hdiff, abs_mul, abs_mul, abs_neg,
        abs_of_pos (one_div_pos.mpr hσ), abs_of_pos (Real.exp_pos _)]
    have hmul : 1 / σ * Real.exp (-c / σ) ≤ 1 / σ := by nlinarith [one_div_pos.mpr hσ]
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)

theorem solution_spherical_kernel_regularity_and_lemma234_audit :
    StatementSphericalKernelRegularityAndLemma234Audit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Sigmoid derivatives and bounds (Eq. (15))
    intro α β δ u hα hβ
    have hs0 := sigmoidBase_pos β δ u
    have hs1 := sigmoidBase_lt_one β δ u
    refine ⟨hasDerivAt_sigmoidRate α β δ u, hasDerivAt_sigmoidDeriv1 α β δ u,
      hasDerivAt_sigmoidDeriv2 α β δ u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold sigmoidRate; positivity
    · unfold sigmoidRate
      have he : 0 < Real.exp (-β * (u - δ)) := Real.exp_pos _
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    · unfold sigmoidDeriv1; positivity
    · unfold sigmoidDeriv1
      have hq : sigmoidBase β δ u * (1 - sigmoidBase β δ u) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (sigmoidBase β δ u - 1 / 2)]
      nlinarith [mul_pos hα hβ]
    · unfold sigmoidRate; norm_num
    · unfold sigmoidDeriv1 sigmoidBase; norm_num; ring
    · unfold sigmoidDeriv2
      have hnz : α * β ^ 2 * sigmoidBase β δ u * (1 - sigmoidBase β δ u) ≠ 0 := by positivity
      constructor
      · intro h0
        have h12 : 1 - 2 * sigmoidBase β δ u = 0 := by
          rcases mul_eq_zero.mp h0 with hbad | hok
          · exact absurd hbad hnz
          · exact hok
        have hsb : sigmoidBase β δ u = 1 / 2 := by linarith
        unfold sigmoidBase at hsb
        have hden : 1 + Real.exp (-β * (u - δ)) ≠ 0 := by positivity
        have h2 : 1 + Real.exp (-β * (u - δ)) = 2 := by
          rw [div_eq_div_iff hden (by norm_num)] at hsb
          linarith
        have hexp : Real.exp (-β * (u - δ)) = Real.exp 0 := by rw [Real.exp_zero]; linarith
        have harg : -β * (u - δ) = 0 := Real.exp_injective hexp
        rcases mul_eq_zero.mp harg with hneg | hsub
        · linarith
        · linarith
      · intro rfl; unfold sigmoidBase; norm_num
    · unfold sigmoidDeriv3 sigmoidBase; norm_num; ring
  · -- Part 2: Sigmoid global Lipschitz
    intro α β δ u v hα hβ
    exact sigmoidRate_lipschitz hα hβ u v
  · -- Part 3: Sharp C^{0,1/2} Hölder bound for arccos & range slip audit
    refine ⟨⟨Real.arccos_neg_one, by rw [Real.arccos_neg_one]; linarith [Real.pi_pos]⟩, ?_, ?_⟩
    · intro s s' hs1 hs2 hs'1 hs'2
      have ha0 : 0 ≤ Real.arccos s := Real.arccos_nonneg s
      have hapi : Real.arccos s ≤ Real.pi := Real.arccos_le_pi s
      have hb0 : 0 ≤ Real.arccos s' := Real.arccos_nonneg s'
      have hbpi : Real.arccos s' ≤ Real.pi := Real.arccos_le_pi s'
      have hca : Real.cos (Real.arccos s) = s := Real.cos_arccos hs1 hs2
      have hcb : Real.cos (Real.arccos s') = s' := Real.cos_arccos hs'1 hs'2
      rcases le_total (Real.arccos s) (Real.arccos s') with hab | hba
      · have h := arccos_half_holder_aux ha0 hab hbpi
        rw [hca, hcb] at h
        have hs_ge : s' ≤ s := by
          rw [← hca, ← hcb]
          exact Real.cos_le_cos_of_nonneg_of_le_pi ha0 hbpi hab
        rw [abs_of_nonpos (by linarith : Real.arccos s - Real.arccos s' ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ s - s')]
        linarith
      · have h := arccos_half_holder_aux hb0 hba hapi
        rw [hcb, hca] at h
        have hs_le : s ≤ s' := by
          rw [← hca, ← hcb]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hb0 hapi hba
        rw [abs_of_nonneg (by linarith : 0 ≤ Real.arccos s - Real.arccos s'),
            abs_of_nonpos (by linarith : s - s' ≤ 0)]
        have : -(s - s') = s' - s := by ring
        rw [this]
        exact h
    · rw [Real.arccos_neg_one, Real.arccos_one, sub_zero, abs_of_pos Real.pi_pos]
      have h2 : |(-1 : ℝ) - 1| = 2 := by norm_num
      rw [h2, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
  · -- Part 4: Refutation of Lemmas 3 & 4 for all alpha > 1/2
    refine ⟨?_, ?_, ?_⟩
    · intro α hα ⟨C, hC, hhold⟩
      have hα0 : 0 < α := by linarith
      obtain ⟨θ, hθ0, _, hθpi2, hlt⟩ :=
        choose_small_theta hα zero_lt_one le_rfl hC 1 zero_lt_one
      have hstep := hhold (Real.cos θ) 1 (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
        (by norm_num) le_rfl
      rw [Real.arccos_cos hθ0.le (by linarith [Real.pi_pos]), Real.arccos_one, sub_zero,
          abs_of_pos hθ0] at hstep
      have hpow := one_sub_cos_rpow_le hθ0 hα0
      have hCpow : C * |Real.cos θ - 1| ^ α ≤ C * θ ^ (2 * α) :=
        mul_le_mul_of_nonneg_left hpow hC
      linarith
    · intro τ₀ c α hc hα ⟨C, hC, hhold⟩
      have hα0 : 0 < α := by linarith
      obtain ⟨θ, hθ0, _, hθpi2, hlt⟩ :=
        choose_small_theta hα (one_div_pos.mpr hc) le_rfl hC 1 zero_lt_one
      have hstep := hhold (Real.cos θ) 1 (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
        (by norm_num) le_rfl
      unfold delayProfile at hstep
      rw [Real.arccos_cos hθ0.le (by linarith [Real.pi_pos]), Real.arccos_one] at hstep
      have hlhs : |τ₀ + θ / c - (τ₀ + 0 / c)| = (1 / c) * θ := by
        have hpos : 0 < (1 / c) * θ := mul_pos (one_div_pos.mpr hc) hθ0
        have heq : τ₀ + θ / c - (τ₀ + 0 / c) = (1 / c) * θ := by ring
        rw [heq, abs_of_pos hpos]
      rw [hlhs] at hstep
      have hCpow : C * |Real.cos θ - 1| ^ α ≤ C * θ ^ (2 * α) :=
        mul_le_mul_of_nonneg_left (one_sub_cos_rpow_le hθ0 hα0) hC
      linarith
    · intro J₁ J₂ σ₁ σ₂ α hσ₂ hσ12 hJJ hα ⟨C, hC, hhold⟩
      have hσ₁ : 0 < σ₁ := lt_trans hσ₂ hσ12
      have hα0 : 0 < α := by linarith
      let A₁ : ℝ := J₁ / σ₁ + J₂ / σ₂
      let A₂ : ℝ := J₁ * Real.exp (-Real.pi / σ₁) / σ₁ + J₂ * Real.exp (-Real.pi / σ₂) / σ₂
      have hA_or : A₁ ≠ 0 ∨ A₂ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨h1, h2⟩
        have hJ₁_ne : J₁ ≠ 0 := by
          intro hz; rw [hz, zero_mul] at hJJ; exact lt_irrefl 0 hJJ
        have hJ₂_eq : J₂ / σ₂ = -(J₁ / σ₁) := by linarith [h1]
        have hA₂' : A₂ = (J₁ / σ₁) * (Real.exp (-Real.pi / σ₁) - Real.exp (-Real.pi / σ₂)) := by
          dsimp [A₂]
          have : J₂ * Real.exp (-Real.pi / σ₂) / σ₂ = (J₂ / σ₂) * Real.exp (-Real.pi / σ₂) := by ring
          rw [this, hJ₂_eq]; ring
        rw [hA₂'] at h2
        rcases mul_eq_zero.mp h2 with hfirst | hsecond
        · exact hJ₁_ne ((div_eq_zero_iff.mp hfirst).resolve_right hσ₁.ne')
        · have hlt : -Real.pi / σ₂ < -Real.pi / σ₁ := by
            have h1 : Real.pi / σ₁ < Real.pi / σ₂ :=
              div_lt_div_of_pos_left Real.pi_pos hσ₂ hσ12
            rw [neg_div, neg_div]; linarith
          have hexp_lt : Real.exp (-Real.pi / σ₂) < Real.exp (-Real.pi / σ₁) :=
            Real.exp_lt_exp.mpr hlt
          linarith
      rcases hA_or with hA₁ | hA₂
      · -- Cusp at s = 1 (theta -> 0+)
        let B : ℝ := |J₁| / (2 * σ₁ ^ 2) + |J₂| / (2 * σ₂ ^ 2)
        have hB : 0 ≤ B := by positivity
        obtain ⟨θ, hθ0, _, hθpi2, hlt⟩ :=
          choose_small_theta hα (abs_pos.mpr hA₁) hB hC 1 zero_lt_one
        have hstep := hhold 1 (Real.cos θ) (by norm_num) le_rfl
          (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
        unfold wizardHatKernel at hstep
        rw [Real.arccos_one, Real.arccos_cos hθ0.le (by linarith [Real.pi_pos])] at hstep
        have he1_low : 1 - θ / σ₁ ≤ Real.exp (-θ / σ₁) := by
          have := Real.add_one_le_exp (-θ / σ₁)
          have hnd : -θ / σ₁ = -(θ / σ₁) := neg_div _ _
          linarith
        have he1_hi : Real.exp (-θ / σ₁) ≤ 1 - θ / σ₁ + (θ / σ₁) ^ 2 / 2 := by
          simpa [neg_div] using exp_neg_le_quad (div_nonneg hθ0.le hσ₁.le)
        have he2_low : 1 - θ / σ₂ ≤ Real.exp (-θ / σ₂) := by
          have := Real.add_one_le_exp (-θ / σ₂)
          have hnd : -θ / σ₂ = -(θ / σ₂) := neg_div _ _
          linarith
        have he2_hi : Real.exp (-θ / σ₂) ≤ 1 - θ / σ₂ + (θ / σ₂) ^ 2 / 2 := by
          simpa [neg_div] using exp_neg_le_quad (div_nonneg hθ0.le hσ₂.le)
        have hr1 : |1 - Real.exp (-θ / σ₁) - θ / σ₁| ≤ (θ / σ₁) ^ 2 / 2 := by
          rw [abs_le]; constructor <;> linarith
        have hr2 : |1 - Real.exp (-θ / σ₂) - θ / σ₂| ≤ (θ / σ₂) ^ 2 / 2 := by
          rw [abs_le]; constructor <;> linarith
        have hrem : |(J₁ * Real.exp (-0 / σ₁) + J₂ * Real.exp (-0 / σ₂)) -
            (J₁ * Real.exp (-θ / σ₁) + J₂ * Real.exp (-θ / σ₂)) - A₁ * θ| ≤ B * θ ^ 2 := by
          have hrewrite : (J₁ * Real.exp (-0 / σ₁) + J₂ * Real.exp (-0 / σ₂)) -
              (J₁ * Real.exp (-θ / σ₁) + J₂ * Real.exp (-θ / σ₂)) - A₁ * θ =
              J₁ * (1 - Real.exp (-θ / σ₁) - θ / σ₁) +
              J₂ * (1 - Real.exp (-θ / σ₂) - θ / σ₂) := by
            dsimp [A₁]; simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring
          rw [hrewrite]
          calc |J₁ * (1 - Real.exp (-θ / σ₁) - θ / σ₁) + J₂ * (1 - Real.exp (-θ / σ₂) - θ / σ₂)|
              ≤ |J₁ * (1 - Real.exp (-θ / σ₁) - θ / σ₁)| +
                |J₂ * (1 - Real.exp (-θ / σ₂) - θ / σ₂)| := abs_add_le _ _
            _ = |J₁| * |1 - Real.exp (-θ / σ₁) - θ / σ₁| +
                |J₂| * |1 - Real.exp (-θ / σ₂) - θ / σ₂| := by rw [abs_mul, abs_mul]
            _ ≤ |J₁| * ((θ / σ₁) ^ 2 / 2) + |J₂| * ((θ / σ₂) ^ 2 / 2) := by
                gcongr
            _ = B * θ ^ 2 := by dsimp [B]; ring
        have hlow : |A₁| * θ - B * θ ^ 2 ≤
            |(J₁ * Real.exp (-0 / σ₁) + J₂ * Real.exp (-0 / σ₂)) -
             (J₁ * Real.exp (-θ / σ₁) + J₂ * Real.exp (-θ / σ₂))| := by
          have htri := abs_sub_abs_le_abs_sub (A₁ * θ)
            ((J₁ * Real.exp (-0 / σ₁) + J₂ * Real.exp (-0 / σ₂)) -
             (J₁ * Real.exp (-θ / σ₁) + J₂ * Real.exp (-θ / σ₂)))
          rw [abs_sub_comm (A₁ * θ), abs_mul, abs_of_pos hθ0] at htri
          linarith
        have hCpow : C * |(1 : ℝ) - Real.cos θ| ^ α ≤ C * θ ^ (2 * α) := by
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (one_sub_cos_rpow_le hθ0 hα0) hC
        linarith
      · -- Cusp at s = -1 (theta -> 0+, s = -cos theta = cos (pi - theta))
        let B : ℝ := |J₁| * Real.exp (-Real.pi / σ₁) / σ₁ ^ 2 +
          |J₂| * Real.exp (-Real.pi / σ₂) / σ₂ ^ 2
        have hB : 0 ≤ B := by positivity
        let δmax : ℝ := min (σ₂ / 2) 1
        have hδ : 0 < δmax := lt_min (by positivity) zero_lt_one
        obtain ⟨θ, hθ0, hθδ, hθpi2, hlt⟩ :=
          choose_small_theta hα (abs_pos.mpr hA₂) hB hC δmax hδ
        have hθσ₂ : θ / σ₂ ≤ 1 / 2 := by
          have h1 : θ ≤ σ₂ / 2 := le_trans hθδ (min_le_left _ _)
          rw [div_le_iff₀ hσ₂]; linarith
        have hθσ₁ : θ / σ₁ ≤ 1 / 2 :=
          le_trans (div_le_div_of_nonneg_left hθ0.le hσ₂ hσ12.le) hθσ₂
        have hstep := hhold (-Real.cos θ) (-1)
          (by linarith [Real.cos_le_one θ]) (by linarith [Real.neg_one_le_cos θ])
          le_rfl (by norm_num)
        unfold wizardHatKernel at hstep
        have harc : Real.arccos (-Real.cos θ) = Real.pi - θ := by
          rw [← Real.cos_pi_sub θ]
          exact Real.arccos_cos (by linarith) (by linarith)
        rw [harc, Real.arccos_neg_one] at hstep
        have he1_low : 1 + θ / σ₁ ≤ Real.exp (θ / σ₁) := by
          have := Real.add_one_le_exp (θ / σ₁); linarith
        have he1_hi : Real.exp (θ / σ₁) ≤ 1 + θ / σ₁ + (θ / σ₁) ^ 2 :=
          exp_le_quad_on_half (div_nonneg hθ0.le hσ₁.le) hθσ₁
        have he2_low : 1 + θ / σ₂ ≤ Real.exp (θ / σ₂) := by
          have := Real.add_one_le_exp (θ / σ₂); linarith
        have he2_hi : Real.exp (θ / σ₂) ≤ 1 + θ / σ₂ + (θ / σ₂) ^ 2 :=
          exp_le_quad_on_half (div_nonneg hθ0.le hσ₂.le) hθσ₂
        have hr1 : |Real.exp (θ / σ₁) - 1 - θ / σ₁| ≤ (θ / σ₁) ^ 2 := by
          rw [abs_le]; constructor <;> linarith
        have hr2 : |Real.exp (θ / σ₂) - 1 - θ / σ₂| ≤ (θ / σ₂) ^ 2 := by
          rw [abs_le]; constructor <;> linarith
        have hsplit1 : Real.exp (-(Real.pi - θ) / σ₁) =
            Real.exp (-Real.pi / σ₁) * Real.exp (θ / σ₁) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsplit2 : Real.exp (-(Real.pi - θ) / σ₂) =
            Real.exp (-Real.pi / σ₂) * Real.exp (θ / σ₂) := by
          rw [← Real.exp_add]; congr 1; ring
        have hrem : |(J₁ * Real.exp (-(Real.pi - θ) / σ₁) + J₂ * Real.exp (-(Real.pi - θ) / σ₂)) -
            (J₁ * Real.exp (-Real.pi / σ₁) + J₂ * Real.exp (-Real.pi / σ₂)) - A₂ * θ| ≤ B * θ ^ 2 := by
          rw [hsplit1, hsplit2]
          have hrewrite :
              (J₁ * (Real.exp (-Real.pi / σ₁) * Real.exp (θ / σ₁)) +
               J₂ * (Real.exp (-Real.pi / σ₂) * Real.exp (θ / σ₂))) -
              (J₁ * Real.exp (-Real.pi / σ₁) + J₂ * Real.exp (-Real.pi / σ₂)) - A₂ * θ =
              J₁ * Real.exp (-Real.pi / σ₁) * (Real.exp (θ / σ₁) - 1 - θ / σ₁) +
              J₂ * Real.exp (-Real.pi / σ₂) * (Real.exp (θ / σ₂) - 1 - θ / σ₂) := by
            dsimp [A₂]; ring
          rw [hrewrite]
          calc |J₁ * Real.exp (-Real.pi / σ₁) * (Real.exp (θ / σ₁) - 1 - θ / σ₁) +
                J₂ * Real.exp (-Real.pi / σ₂) * (Real.exp (θ / σ₂) - 1 - θ / σ₂)|
              ≤ |J₁ * Real.exp (-Real.pi / σ₁) * (Real.exp (θ / σ₁) - 1 - θ / σ₁)| +
                |J₂ * Real.exp (-Real.pi / σ₂) * (Real.exp (θ / σ₂) - 1 - θ / σ₂)| := abs_add_le _ _
            _ = |J₁| * Real.exp (-Real.pi / σ₁) * |Real.exp (θ / σ₁) - 1 - θ / σ₁| +
                |J₂| * Real.exp (-Real.pi / σ₂) * |Real.exp (θ / σ₂) - 1 - θ / σ₂| := by
                rw [abs_mul, abs_mul, abs_mul, abs_mul,
                    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            _ ≤ |J₁| * Real.exp (-Real.pi / σ₁) * (θ / σ₁) ^ 2 +
                |J₂| * Real.exp (-Real.pi / σ₂) * (θ / σ₂) ^ 2 := by gcongr
            _ = B * θ ^ 2 := by dsimp [B]; ring
        have hlow : |A₂| * θ - B * θ ^ 2 ≤
            |(J₁ * Real.exp (-(Real.pi - θ) / σ₁) + J₂ * Real.exp (-(Real.pi - θ) / σ₂)) -
             (J₁ * Real.exp (-Real.pi / σ₁) + J₂ * Real.exp (-Real.pi / σ₂))| := by
          have htri := abs_sub_abs_le_abs_sub (A₂ * θ)
            ((J₁ * Real.exp (-(Real.pi - θ) / σ₁) + J₂ * Real.exp (-(Real.pi - θ) / σ₂)) -
             (J₁ * Real.exp (-Real.pi / σ₁) + J₂ * Real.exp (-Real.pi / σ₂)))
          rw [abs_sub_comm (A₂ * θ), abs_mul, abs_of_pos hθ0] at htri
          linarith
        have hCpow : C * |-Real.cos θ - -1| ^ α ≤ C * θ ^ (2 * α) := by
          have heq : |-Real.cos θ - -1| = |Real.cos θ - 1| := by
            rw [← abs_neg (Real.cos θ - 1)]; congr 1; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (one_sub_cos_rpow_le hθ0 hα0) hC
        linarith
  · -- Part 5: Direct spherical-metric C^{0,1} / C^{0,alpha} repair on S^2 x S^2
    intro J₁ J₂ σ₁ σ₂ τ₀ c d₁ d₂ hσ₁ hσ₂ hc hd₁ hd₂
    have hw_lip : |wizardHatDist J₁ J₂ σ₁ σ₂ d₁ - wizardHatDist J₁ J₂ σ₁ σ₂ d₂| ≤
        (|J₁| / σ₁ + |J₂| / σ₂) * |d₁ - d₂| := by
      unfold wizardHatDist
      have hrew : J₁ * Real.exp (-d₁ / σ₁) + J₂ * Real.exp (-d₁ / σ₂) -
          (J₁ * Real.exp (-d₂ / σ₁) + J₂ * Real.exp (-d₂ / σ₂)) =
          J₁ * (Real.exp (-d₁ / σ₁) - Real.exp (-d₂ / σ₁)) +
          J₂ * (Real.exp (-d₁ / σ₂) - Real.exp (-d₂ / σ₂)) := by ring
      rw [hrew]
      calc |J₁ * (Real.exp (-d₁ / σ₁) - Real.exp (-d₂ / σ₁)) +
            J₂ * (Real.exp (-d₁ / σ₂) - Real.exp (-d₂ / σ₂))|
          ≤ |J₁| * |Real.exp (-d₁ / σ₁) - Real.exp (-d₂ / σ₁)| +
            |J₂| * |Real.exp (-d₁ / σ₂) - Real.exp (-d₂ / σ₂)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |J₁| * ((1 / σ₁) * |d₁ - d₂|) + |J₂| * ((1 / σ₂) * |d₁ - d₂|) := by
            gcongr
            · exact exp_neg_div_lipschitz hσ₁ hd₁ hd₂
            · exact exp_neg_div_lipschitz hσ₂ hd₁ hd₂
        _ = (|J₁| / σ₁ + |J₂| / σ₂) * |d₁ - d₂| := by ring
    have hτ_lip : |delayDist τ₀ c d₁ - delayDist τ₀ c d₂| = (1 / c) * |d₁ - d₂| := by
      unfold delayDist
      have hrew : τ₀ + d₁ / c - (τ₀ + d₂ / c) = (1 / c) * (d₁ - d₂) := by ring
      rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hc)]
    refine ⟨hw_lip, hτ_lip, ?_⟩
    intro α hα0 hα1 hd₁pi hd₂pi
    have hd_le_pi : |d₁ - d₂| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith
    have hpow_le : |d₁ - d₂| ≤ Real.pi ^ (1 - α) * |d₁ - d₂| ^ α := by
      rcases eq_or_lt_of_le (abs_nonneg (d₁ - d₂)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
      · have h1 : |d₁ - d₂| ^ (1 - α) ≤ Real.pi ^ (1 - α) :=
          Real.rpow_le_rpow hpos.le hd_le_pi (by linarith)
        have h2 : |d₁ - d₂| = |d₁ - d₂| ^ (1 - α) * |d₁ - d₂| ^ α := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        calc |d₁ - d₂| = |d₁ - d₂| ^ (1 - α) * |d₁ - d₂| ^ α := h2
          _ ≤ Real.pi ^ (1 - α) * |d₁ - d₂| ^ α :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
    constructor
    · calc |wizardHatDist J₁ J₂ σ₁ σ₂ d₁ - wizardHatDist J₁ J₂ σ₁ σ₂ d₂|
          ≤ (|J₁| / σ₁ + |J₂| / σ₂) * |d₁ - d₂| := hw_lip
        _ ≤ (|J₁| / σ₁ + |J₂| / σ₂) * (Real.pi ^ (1 - α) * |d₁ - d₂| ^ α) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (|J₁| / σ₁ + |J₂| / σ₂) * Real.pi ^ (1 - α) * |d₁ - d₂| ^ α := by ring
    · rw [hτ_lip]
      calc (1 / c) * |d₁ - d₂|
          ≤ (1 / c) * (Real.pi ^ (1 - α) * |d₁ - d₂| ^ α) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (1 / c) * Real.pi ^ (1 - α) * |d₁ - d₂| ^ α := by ring
  · -- Part 6: Lemma 2 global-Lipschitz counterexample
    have hconst : ∀ M : ℝ, 0 < M →
        lemma2DiffOp M 1 0 - lemma2DiffOp M 1 (2 / M) =
          2 * Real.pi * (Real.exp 1 - 1) ^ 3 / ((Real.exp 1 + 1) * (Real.exp 1 ^ 2 + 1)) := by
      intro M hM
      unfold lemma2DiffOp sigmoidRate
      have hM0 : -M * 0 = 0 := by ring
      have hM2 : -M * (2 / M) = -2 := by field_simp [hM.ne']
      rw [hM0, hM2]
      have he1 : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have he2 : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he_m2 : Real.exp (-2 : ℝ) = (Real.exp 1 ^ 2)⁻¹ := by
        rw [Real.exp_neg, he2]
      have h0 : Real.exp (0 : ℝ) = 1 := Real.exp_zero
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have h1a : -(1 : ℝ) * (0 + 1 - 0) = -1 := by ring
      have h1b : -(1 : ℝ) * (0 - 0) = 0 := by ring
      have h1c : -(1 : ℝ) * (-2 + 1 - 0) = 1 := by ring
      have h1d : -(1 : ℝ) * (-2 - 0) = 2 := by ring
      rw [h1a, h1b, h1c, h1d, he1, h0, he2]
      have hd1 : 1 + (Real.exp 1)⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + Real.exp 1 ≠ 0 := by positivity
      have hd3 : 1 + Real.exp 1 ^ 2 ≠ 0 := by positivity
      have hd4 : Real.exp 1 ≠ 0 := he_pos.ne'
      field_simp [hd1, hd2, hd3, hd4]
      ring
    refine ⟨hconst, ?_⟩
    intro α L hα
    let c₀ : ℝ := 2 * Real.pi * (Real.exp 1 - 1) ^ 3 / ((Real.exp 1 + 1) * (Real.exp 1 ^ 2 + 1))
    have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hc₀ : 0 < c₀ := by
      dsimp [c₀]
      have hnum : 0 < 2 * Real.pi * (Real.exp 1 - 1) ^ 3 := by
        have h1 : 0 < Real.exp 1 - 1 := by linarith
        positivity
      have hden : 0 < (Real.exp 1 + 1) * (Real.exp 1 ^ 2 + 1) := by positivity
      exact div_pos hnum hden
    let M : ℝ := max 1 (2 * ((max L 0 + 1) / c₀) ^ (1 / α))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨M, hM1, ?_⟩
    rw [hconst M hM_pos, abs_of_pos hc₀]
    have hM_ge : 2 * ((max L 0 + 1) / c₀) ^ (1 / α) ≤ M := le_max_right _ _
    have hhalf_ge : ((max L 0 + 1) / c₀) ^ (1 / α) ≤ M / 2 := by linarith
    have hpow : (max L 0 + 1) / c₀ ≤ (M / 2) ^ α := by
      calc (max L 0 + 1) / c₀ = (((max L 0 + 1) / c₀) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (max L 0 + 1) / c₀),
                one_div_mul_cancel hα.ne', Real.rpow_one]
        _ ≤ (M / 2) ^ α := Real.rpow_le_rpow (by positivity) hhalf_ge hα.le
    have hdiv : c₀ / (2 / M) ^ α = c₀ * (M / 2) ^ α := by
      have h1 : (2 / M) ^ α = ((M / 2) ^ α)⁻¹ := by
        rw [← Real.inv_rpow (by positivity : (0 : ℝ) ≤ M / 2), inv_div]
      rw [h1, div_inv_eq_mul]
    rw [hdiv]
    have hmul : max L 0 + 1 ≤ c₀ * (M / 2) ^ α := by
      have := mul_le_mul_of_nonneg_left hpow hc₀.le
      rwa [mul_div_cancel₀ _ hc₀.ne'] at this
    linarith [le_max_left L 0]

/-! ## Theorem 2: Appendix B Legendre-exponential integrals `H_n(a)`, `I_n(a)` and Theorem 4 -/

private lemma legendrePoly_rec (n : ℕ) :
    ((n : ℝ) + 2) • legendrePoly (n + 2) =
      (2 * (n : ℝ) + 3) • (Polynomial.X * legendrePoly (n + 1)) -
      ((n : ℝ) + 1) • legendrePoly n := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [legendrePoly, smul_sub, smul_smul]
  congr 1
  · congr 1; field_simp [hn]
  · congr 1; field_simp [hn]

private lemma legendrePoly_eval_one_and_neg_one (n : ℕ) :
    (legendrePoly n).eval 1 = 1 ∧ (legendrePoly n).eval (-1) = (-1 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [legendrePoly]
    | 1 => simp [legendrePoly]
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hrec := legendrePoly_rec k
      have h1 := congrArg (Polynomial.eval (1 : ℝ)) hrec
      have hm1 := congrArg (Polynomial.eval (-1 : ℝ)) hrec
      simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, smul_eq_mul, hk0.1, hk1.1, hk0.2, hk1.2] at h1 hm1
      have hden : (k : ℝ) + 2 ≠ 0 := by positivity
      constructor
      · apply mul_left_cancel₀ hden; linarith
      · apply mul_left_cancel₀ hden
        have hpow1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
        have hpow2 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by ring
        rw [hpow1] at hm1
        rw [hpow2]
        linarith

private lemma legendrePoly_deriv_pair (n : ℕ) :
    (Polynomial.derivative (legendrePoly (n + 1)) - Polynomial.X * Polynomial.derivative (legendrePoly n) =
      ((n : ℝ) + 1) • legendrePoly n) ∧
    (Polynomial.X * Polynomial.derivative (legendrePoly (n + 1)) - Polynomial.derivative (legendrePoly n) =
      ((n : ℝ) + 1) • legendrePoly (n + 1)) := by
  induction n with
  | zero =>
    constructor
    · simp [legendrePoly]
    · simp [legendrePoly]
  | succ k ih =>
    rcases ih with ⟨hBk, hAk1⟩
    have hrec := legendrePoly_rec k
    have hd := congrArg Polynomial.derivative hrec
    simp only [Polynomial.derivative_smul, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, smul_add] at hd
    have hB_next : Polynomial.derivative (legendrePoly (k + 2)) -
        Polynomial.X * Polynomial.derivative (legendrePoly (k + 1)) =
        ((k : ℝ) + 2) • legendrePoly (k + 1) := by
      have hPk_d : Polynomial.derivative (legendrePoly k) =
          Polynomial.X * Polynomial.derivative (legendrePoly (k + 1)) -
          ((k : ℝ) + 1) • legendrePoly (k + 1) := by
        rw [← hAk1]; abel
      rw [hPk_d] at hd
      have hcomb : ((k : ℝ) + 2) • (Polynomial.derivative (legendrePoly (k + 2)) -
          Polynomial.X * Polynomial.derivative (legendrePoly (k + 1))) =
          ((k : ℝ) + 2) • (((k : ℝ) + 2) • legendrePoly (k + 1)) := by
        rw [smul_sub, hd]
        ext i
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_smul,
          smul_eq_mul]
        ring
      have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
      ext i
      have hi := congrArg (fun p : Polynomial ℝ => p.coeff i) hcomb
      simp only [Polynomial.coeff_smul, smul_eq_mul] at hi
      exact mul_left_cancel₀ hne hi
    have hA_next : Polynomial.X * Polynomial.derivative (legendrePoly (k + 2)) -
        Polynomial.derivative (legendrePoly (k + 1)) =
        ((k : ℝ) + 2) • legendrePoly (k + 2) := by
      have hX2 : (Polynomial.X ^ 2 - 1) * Polynomial.derivative (legendrePoly (k + 1)) =
          ((k : ℝ) + 1) • (Polynomial.X * legendrePoly (k + 1) - legendrePoly k) := by
        have h1 := congrArg (fun p => Polynomial.X * p) hAk1
        have h2 : Polynomial.X * (Polynomial.X * Polynomial.derivative (legendrePoly (k + 1)) -
            Polynomial.derivative (legendrePoly k)) -
            (Polynomial.derivative (legendrePoly (k + 1)) -
            Polynomial.X * Polynomial.derivative (legendrePoly k)) =
            (Polynomial.X ^ 2 - 1) * Polynomial.derivative (legendrePoly (k + 1)) := by ring
        rw [← h2, h1, hBk, mul_smul_comm, ← smul_sub]
      have hP2_d : Polynomial.derivative (legendrePoly (k + 2)) =
          Polynomial.X * Polynomial.derivative (legendrePoly (k + 1)) +
          ((k : ℝ) + 2) • legendrePoly (k + 1) := by
        rw [← hB_next]; abel
      rw [hP2_d]
      have hrew : Polynomial.X * (Polynomial.X * Polynomial.derivative (legendrePoly (k + 1)) +
            ((k : ℝ) + 2) • legendrePoly (k + 1)) -
          Polynomial.derivative (legendrePoly (k + 1)) =
          (Polynomial.X ^ 2 - 1) * Polynomial.derivative (legendrePoly (k + 1)) +
          ((k : ℝ) + 2) • (Polynomial.X * legendrePoly (k + 1)) := by
        rw [mul_add, mul_smul_comm]; ring
      rw [hrew, hX2, hrec]
      ext i
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
      ring
    have hkcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hkcast]
    exact ⟨hB_next, hA_next⟩

private lemma legendrePoly_deriv_diff {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (legendrePoly (n + 1)) - Polynomial.derivative (legendrePoly (n - 1)) =
      (2 * (n : ℝ) + 1) • legendrePoly n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k from rfl]
  have h1 := (legendrePoly_deriv_pair (k + 1)).1
  have h2 := (legendrePoly_deriv_pair k).2
  have hsum : (Polynomial.derivative (legendrePoly (k + 2)) -
        Polynomial.X * Polynomial.derivative (legendrePoly (k + 1))) +
      (Polynomial.X * Polynomial.derivative (legendrePoly (k + 1)) -
        Polynomial.derivative (legendrePoly k)) =
      Polynomial.derivative (legendrePoly (k + 2)) - Polynomial.derivative (legendrePoly k) := by
    abel
  rw [← hsum, h1, h2]
  ext i
  simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma complex_sq_add_nat_sq_ne_zero {a : ℂ} (ha : a.re ≠ 0) (k : ℕ) :
    a ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.add_re, sq, Complex.mul_im, Complex.mul_re,
    Complex.natCast_im, Complex.natCast_re, mul_zero, zero_mul, add_zero, sub_zero,
    Complex.zero_im, Complex.zero_re] at him hre
  have haim : a.im = 0 := by
    have : 2 * a.re * a.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · rcases mul_eq_zero.mp h1 with h20 | hre0
      · norm_num at h20
      · exact absurd hre0 ha
    · exact h2
  rw [haim] at hre
  nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (k : ℝ)]

private lemma complex_sub_I_mul_ne_zero {a : ℂ} (ha : a.re ≠ 0) (r : ℝ) :
    a - Complex.I * (r : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
  exact ha hre

private lemma complex_add_I_mul_ne_zero {a : ℂ} (ha : a.re ≠ 0) (r : ℝ) :
    a + Complex.I * (r : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
    Complex.zero_re] at hre
  exact ha hre

private lemma complex_exp_two_pi_ne_one {a : ℂ} (ha : a.re ≠ 0) :
    Complex.exp (2 * a * (Real.pi : ℂ)) ≠ 1 := by
  intro h1
  have hnorm := congrArg norm h1
  rw [Complex.norm_exp, norm_one] at hnorm
  have hre : (2 * a * (Real.pi : ℂ)).re = 2 * a.re * Real.pi := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_eq_one_iff] at hnorm
  have hne : 2 * a.re * Real.pi ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) Real.pi_ne_zero
  exact hne hnorm

private lemma hasDerivAt_complex_exp_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ))) (z * Complex.exp (z * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  have h2 := h1.cexp
  refine h2.congr_deriv ?_; ring

private lemma integral_exp_mul_zero_pi {z : ℂ} (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, Complex.exp (z * (t : ℂ))) =
      (Complex.exp (z * (Real.pi : ℂ)) - 1) / z := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ)) / z) (Complex.exp (z * (t : ℂ))) t := by
    intro t _
    have h := (hasDerivAt_complex_exp_mul z t).div_const z
    refine h.congr_deriv ?_
    field_simp [hz]
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (z * (t : ℂ)))
      MeasureTheory.volume 0 Real.pi :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_div]

private lemma H_int_zero {a : ℂ} (ha : a ≠ 0) :
    H_int 0 a = (Complex.exp (a * (Real.pi : ℂ)) - 1) / a := by
  unfold H_int
  simp only [legendrePoly, Polynomial.eval_one, Complex.ofReal_one, mul_one]
  exact integral_exp_mul_zero_pi ha

private lemma H_int_one {a : ℂ} (ha : a.re ≠ 0) :
    H_int 1 a = -a * (Complex.exp (a * (Real.pi : ℂ)) + 1) / (a ^ 2 + 1) := by
  unfold H_int
  simp only [legendrePoly, Polynomial.eval_X]
  have hrew : (fun t : ℝ => Complex.exp (a * (t : ℂ)) * (Real.cos t : ℂ)) =
      fun t : ℝ => (1 / 2 : ℂ) * Complex.exp ((a + Complex.I) * (t : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp ((a - Complex.I) * (t : ℂ)) := by
    ext t
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : a * (t : ℂ) + (t : ℂ) * Complex.I = (a + Complex.I) * (t : ℂ) := by ring
    have h2 : a * (t : ℂ) + -(t : ℂ) * Complex.I = (a - Complex.I) * (t : ℂ) := by ring
    rw [mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add, h1, h2]
    ring
  rw [hrew]
  have hc1 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℂ) * Complex.exp ((a + Complex.I) * (t : ℂ)))
      MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℂ) * Complex.exp ((a - Complex.I) * (t : ℂ)))
      MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hz1 : a + Complex.I ≠ 0 := by simpa using complex_add_I_mul_ne_zero ha 1
  have hz2 : a - Complex.I ≠ 0 := by simpa using complex_sub_I_mul_ne_zero ha 1
  rw [integral_exp_mul_zero_pi hz1, integral_exp_mul_zero_pi hz2]
  have hexp1 : Complex.exp ((a + Complex.I) * (Real.pi : ℂ)) = -Complex.exp (a * (Real.pi : ℂ)) := by
    rw [add_mul, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  have hexp2 : Complex.exp ((a - Complex.I) * (Real.pi : ℂ)) = -Complex.exp (a * (Real.pi : ℂ)) := by
    rw [sub_mul, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  rw [hexp1, hexp2]
  have ha2 : a ^ 2 + 1 ≠ 0 := by simpa using complex_sq_add_nat_sq_ne_zero ha 1
  field_simp [hz1, hz2, ha2]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma I_int_eq_H_diff (n : ℕ) (a : ℂ) :
    I_int n a = (1 / (2 * Complex.I)) * (H_int n (a + Complex.I) - H_int n (a - Complex.I)) := by
  unfold I_int H_int
  have hcont : ∀ z : ℂ, IntervalIntegrable
      (fun t : ℝ => Complex.exp (z * (t : ℂ)) * (((legendrePoly n).eval (Real.cos t) : ℝ) : ℂ))
      MeasureTheory.volume 0 Real.pi := by
    intro z
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp
        ((legendrePoly n).continuous.comp Real.continuous_cos))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hcont (a + Complex.I)) (hcont (a - Complex.I)),
      ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : (a + Complex.I) * (t : ℂ) = a * (t : ℂ) + (t : ℂ) * Complex.I := by ring
  have h2 : (a - Complex.I) * (t : ℂ) = a * (t : ℂ) + -((t : ℂ) * Complex.I) := by ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [hI]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma I_int_zero {a : ℂ} (ha : a.re ≠ 0) :
    I_int 0 a = (1 + Complex.exp (a * (Real.pi : ℂ))) / (a ^ 2 + 1) := by
  rw [I_int_eq_H_diff]
  have hz1 : a + Complex.I ≠ 0 := by simpa using complex_add_I_mul_ne_zero ha 1
  have hz2 : a - Complex.I ≠ 0 := by simpa using complex_sub_I_mul_ne_zero ha 1
  rw [H_int_zero hz1, H_int_zero hz2]
  have hexp1 : Complex.exp ((a + Complex.I) * (Real.pi : ℂ)) = -Complex.exp (a * (Real.pi : ℂ)) := by
    rw [add_mul, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  have hexp2 : Complex.exp ((a - Complex.I) * (Real.pi : ℂ)) = -Complex.exp (a * (Real.pi : ℂ)) := by
    rw [sub_mul, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  rw [hexp1, hexp2]
  have ha2 : a ^ 2 + 1 ≠ 0 := by simpa using complex_sq_add_nat_sq_ne_zero ha 1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  field_simp [hz1, hz2, ha2, hI]
  ring_nf; simp only [hI3]; ring

private lemma I_int_one {a : ℂ} (ha : a.re ≠ 0) :
    I_int 1 a = (1 - Complex.exp (a * (Real.pi : ℂ))) / (a ^ 2 + 4) := by
  rw [I_int_eq_H_diff]
  have hap : (a + Complex.I).re ≠ 0 := by simpa using ha
  have ham : (a - Complex.I).re ≠ 0 := by simpa using ha
  rw [H_int_one hap, H_int_one ham]
  have hexp1 : Complex.exp ((a + Complex.I) * (Real.pi : ℂ)) = -Complex.exp (a * (Real.pi : ℂ)) := by
    rw [add_mul, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  have hexp2 : Complex.exp ((a - Complex.I) * (Real.pi : ℂ)) = -Complex.exp (a * (Real.pi : ℂ)) := by
    rw [sub_mul, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  rw [hexp1, hexp2]
  have hd1 : (a + Complex.I) ^ 2 + 1 ≠ 0 := by simpa using complex_sq_add_nat_sq_ne_zero hap 1
  have hd2 : (a - Complex.I) ^ 2 + 1 ≠ 0 := by simpa using complex_sq_add_nat_sq_ne_zero ham 1
  have hd4 : a ^ 2 + 4 ≠ 0 := by
    have h := complex_sq_add_nat_sq_ne_zero ha 2
    norm_num at h; exact h
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI5 : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hI3, Complex.I_sq]; ring
  field_simp [hd1, hd2, hd4, hI]
  ring_nf; simp only [hI3, hI5]; ring

private lemma appendixB_B4 {n : ℕ} (hn : 1 ≤ n) (a : ℂ) :
    ((n : ℂ) + 1) * H_int (n + 1) a + (n : ℂ) * H_int (n - 1) a =
      ((2 * (n : ℂ) + 1) / 2) * (H_int n (a + Complex.I) + H_int n (a - Complex.I)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k from rfl]
  unfold H_int
  have hcont : ∀ (m : ℕ) (z : ℂ), IntervalIntegrable
      (fun t : ℝ => Complex.exp (z * (t : ℂ)) * (((legendrePoly m).eval (Real.cos t) : ℝ) : ℂ))
      MeasureTheory.volume 0 Real.pi := by
    intro m z
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp
        ((legendrePoly m).continuous.comp Real.continuous_cos))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hcont (k + 2) a).const_mul _) ((hcont k a).const_mul _),
      ← intervalIntegral.integral_add (hcont (k + 1) (a + Complex.I)) (hcont (k + 1) (a - Complex.I)),
      ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  have hrec := congrArg (Polynomial.eval (Real.cos t)) (legendrePoly_rec k)
  simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    smul_eq_mul] at hrec
  have hrecC : ((k : ℂ) + 2) * (((legendrePoly (k + 2)).eval (Real.cos t) : ℝ) : ℂ) +
      ((k : ℂ) + 1) * (((legendrePoly k).eval (Real.cos t) : ℝ) : ℂ) =
      (2 * (k : ℂ) + 3) * (Real.cos t : ℂ) *
        (((legendrePoly (k + 1)).eval (Real.cos t) : ℝ) : ℂ) := by
    have hreal : ((k : ℝ) + 2) * (legendrePoly (k + 2)).eval (Real.cos t) +
        ((k : ℝ) + 1) * (legendrePoly k).eval (Real.cos t) =
        (2 * (k : ℝ) + 3) * Real.cos t * (legendrePoly (k + 1)).eval (Real.cos t) := by
      linarith
    have hC := congrArg (fun r : ℝ => (r : ℂ)) hreal
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] using hC
  have hcos : (Real.cos t : ℂ) * Complex.exp (a * (t : ℂ)) =
      (1 / 2 : ℂ) * (Complex.exp ((a + Complex.I) * (t : ℂ)) +
        Complex.exp ((a - Complex.I) * (t : ℂ))) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (a + Complex.I) * (t : ℂ) = a * (t : ℂ) + (t : ℂ) * Complex.I := by ring
    have h2 : (a - Complex.I) * (t : ℂ) = a * (t : ℂ) + -((t : ℂ) * Complex.I) := by ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add]
    ring
  push_cast
  calc (((k : ℂ) + 1) + 1) *
        (Complex.exp (a * (t : ℂ)) * (((legendrePoly (k + 2)).eval (Real.cos t) : ℝ) : ℂ)) +
      ((k : ℂ) + 1) *
        (Complex.exp (a * (t : ℂ)) * (((legendrePoly k).eval (Real.cos t) : ℝ) : ℂ))
      = Complex.exp (a * (t : ℂ)) *
          (((k : ℂ) + 2) * (((legendrePoly (k + 2)).eval (Real.cos t) : ℝ) : ℂ) +
           ((k : ℂ) + 1) * (((legendrePoly k).eval (Real.cos t) : ℝ) : ℂ)) := by ring
    _ = (2 * (k : ℂ) + 3) * ((Real.cos t : ℂ) * Complex.exp (a * (t : ℂ))) *
          (((legendrePoly (k + 1)).eval (Real.cos t) : ℝ) : ℂ) := by rw [hrecC]; ring
    _ = (2 * ((k : ℂ) + 1) + 1) / 2 *
          (Complex.exp ((a + Complex.I) * (t : ℂ)) * (((legendrePoly (k + 1)).eval (Real.cos t) : ℝ) : ℂ) +
           Complex.exp ((a - Complex.I) * (t : ℂ)) * (((legendrePoly (k + 1)).eval (Real.cos t) : ℝ) : ℂ)) := by
        rw [hcos]; ring

private lemma appendixB_B5_I {n : ℕ} (hn : 1 ≤ n) (a : ℂ) :
    a * (H_int (n + 1) a - H_int (n - 1) a) = (2 * (n : ℂ) + 1) * I_int n a := by
  let u : ℝ → ℂ := fun t => Complex.exp (a * (t : ℂ))
  let u' : ℝ → ℂ := fun t => a * Complex.exp (a * (t : ℂ))
  let v : ℝ → ℂ := fun t =>
    (((legendrePoly (n + 1)).eval (Real.cos t) - (legendrePoly (n - 1)).eval (Real.cos t) : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t =>
    -((2 * (n : ℂ) + 1) * (Real.sin t : ℂ) * (((legendrePoly n).eval (Real.cos t) : ℝ) : ℂ))
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' t) t := fun t _ =>
    hasDerivAt_complex_exp_mul a t
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' t) t := by
    intro t _
    have hdiff_real : HasDerivAt
        (fun s : ℝ => (legendrePoly (n + 1)).eval (Real.cos s) - (legendrePoly (n - 1)).eval (Real.cos s))
        (-((2 * (n : ℝ) + 1) * Real.sin t * (legendrePoly n).eval (Real.cos t))) t := by
      have hp1 := ((legendrePoly (n + 1)).hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
      have hp2 := ((legendrePoly (n - 1)).hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
      have hsub := hp1.sub hp2
      refine hsub.congr_deriv ?_
      have hdd := congrArg (Polynomial.eval (Real.cos t)) (legendrePoly_deriv_diff hn)
      simp only [Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul] at hdd
      linear_combination -Real.sin t * hdd
    have hC := hdiff_real.ofReal_comp
    refine hC.congr_deriv ?_
    dsimp [v']
    push_cast
    ring
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin) |>.mul
      (Complex.continuous_ofReal.comp
        ((legendrePoly n).continuous.comp Real.continuous_cos))).neg.intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hv0 : v 0 = 0 := by
    dsimp [v]
    rw [Real.cos_zero, (legendrePoly_eval_one_and_neg_one (n + 1)).1,
        (legendrePoly_eval_one_and_neg_one (n - 1)).1, sub_self, Complex.ofReal_zero]
  have hvpi : v Real.pi = 0 := by
    dsimp [v]
    rw [Real.cos_pi, (legendrePoly_eval_one_and_neg_one (n + 1)).2,
        (legendrePoly_eval_one_and_neg_one (n - 1)).2]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpow : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ (k + 1 - 1) := by
      rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k from rfl]
      ring
    rw [hpow, sub_self, Complex.ofReal_zero]
  rw [hv0, hvpi, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs_eq : (∫ t in (0 : ℝ)..Real.pi, u t * v' t) = -((2 * (n : ℂ) + 1) * I_int n a) := by
    unfold I_int
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext t; dsimp [u, v']; ring
  have hrhs_eq : (∫ t in (0 : ℝ)..Real.pi, u' t * v t) = a * (H_int (n + 1) a - H_int (n - 1) a) := by
    unfold H_int
    have hcont : ∀ m : ℕ, IntervalIntegrable
        (fun t : ℝ => Complex.exp (a * (t : ℂ)) * (((legendrePoly m).eval (Real.cos t) : ℝ) : ℂ))
        MeasureTheory.volume 0 Real.pi := by
      intro m
      exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp
          ((legendrePoly m).continuous.comp Real.continuous_cos))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hcont (n + 1)) (hcont (n - 1)),
        ← intervalIntegral.integral_const_mul]
    congr 1; ext t; dsimp [u', v]; push_cast; ring
  rw [hlhs_eq, hrhs_eq] at hibp
  exact (neg_inj.mp hibp).symm

private lemma appendixB_B5 {n : ℕ} (hn : 1 ≤ n) (a : ℂ) :
    a * (H_int (n + 1) a - H_int (n - 1) a) =
      ((2 * (n : ℂ) + 1) / (2 * Complex.I)) * (H_int n (a + Complex.I) - H_int n (a - Complex.I)) := by
  rw [appendixB_B5_I hn a, I_int_eq_H_diff n a]
  ring

private lemma appendixB_B6_exact {n : ℕ} (hn : 1 ≤ n) (a : ℂ) :
    ((n : ℂ) + 1 + Complex.I * a) * H_int (n + 1) a + ((n : ℂ) - Complex.I * a) * H_int (n - 1) a =
      (2 * (n : ℂ) + 1) * H_int n (a + Complex.I) := by
  have h4 := appendixB_B4 hn a
  have h5 := appendixB_B5 hn a
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h5i : Complex.I * (a * (H_int (n + 1) a - H_int (n - 1) a)) =
      ((2 * (n : ℂ) + 1) / 2) * (H_int n (a + Complex.I) - H_int n (a - Complex.I)) := by
    rw [h5]; field_simp [hI]
  calc ((n : ℂ) + 1 + Complex.I * a) * H_int (n + 1) a +
        ((n : ℂ) - Complex.I * a) * H_int (n - 1) a
      = (((n : ℂ) + 1) * H_int (n + 1) a + (n : ℂ) * H_int (n - 1) a) +
        Complex.I * (a * (H_int (n + 1) a - H_int (n - 1) a)) := by ring
    _ = ((2 * (n : ℂ) + 1) / 2) * (H_int n (a + Complex.I) + H_int n (a - Complex.I)) +
        ((2 * (n : ℂ) + 1) / 2) * (H_int n (a + Complex.I) - H_int n (a - Complex.I)) := by
        rw [h4, h5i]
    _ = (2 * (n : ℂ) + 1) * H_int n (a + Complex.I) := by ring

private lemma appendixB_B3_and_B8 (n : ℕ) :
    ∀ a : ℂ, a.re ≠ 0 →
      H_int (n + 1) a * H_int n a = B3ExactRHS n a ∧
      H_int (n + 1) a = ((a - Complex.I * (n : ℂ)) / (a - Complex.I * ((n : ℂ) + 1))) *
        H_int n (a + Complex.I) := by
  induction n with
  | zero =>
    intro a ha
    have ha0 : a ≠ 0 := by
      intro hz; apply ha; simp [hz]
    have hap : a + Complex.I ≠ 0 := by simpa using complex_add_I_mul_ne_zero ha 1
    have ham : a - Complex.I ≠ 0 := by simpa using complex_sub_I_mul_ne_zero ha 1
    have ha2 : a ^ 2 + 1 ≠ 0 := by simpa using complex_sq_add_nat_sq_ne_zero ha 1
    rw [H_int_zero ha0, H_int_one ha, H_int_zero hap]
    have hexp1 : Complex.exp ((a + Complex.I) * (Real.pi : ℂ)) = -Complex.exp (a * (Real.pi : ℂ)) := by
      rw [add_mul, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      ring
    have hexp2 : Complex.exp (2 * a * (Real.pi : ℂ)) = Complex.exp (a * (Real.pi : ℂ)) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    constructor
    · unfold B3ExactRHS
      rw [hexp2]
      push_cast
      field_simp [ha0, ha2]
      ring
    · rw [hexp1]
      push_cast
      field_simp [hap, ham, ha2]
      ring_nf; simp only [Complex.I_sq]; ring
  | succ k ih =>
    intro a ha
    have hap : (a + Complex.I).re ≠ 0 := by simpa using ha
    obtain ⟨hB3_k, hB8_k⟩ := ih a ha
    obtain ⟨hB3_kp, _⟩ := ih (a + Complex.I) hap
    have hB6 := appendixB_B6_exact (show 1 ≤ k + 1 by omega) a
    have hmul := congrArg (fun z : ℂ => z * H_int (k + 1) a) hB6
    have hexp_shift : Complex.exp (2 * (a + Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (2 * a * (Real.pi : ℂ)) := by
      have harg : 2 * (a + Complex.I) * (Real.pi : ℂ) =
          2 * a * (Real.pi : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hH_prod : H_int (k + 1) (a + Complex.I) * H_int (k + 1) a =
        ((a - Complex.I * (k : ℂ)) / (a - Complex.I * ((k : ℂ) + 1))) *
          B3ExactRHS k (a + Complex.I) := by
      calc H_int (k + 1) (a + Complex.I) * H_int (k + 1) a
          = H_int (k + 1) (a + Complex.I) *
              (((a - Complex.I * (k : ℂ)) / (a - Complex.I * ((k : ℂ) + 1))) *
                H_int k (a + Complex.I)) := by rw [hB8_k]
        _ = ((a - Complex.I * (k : ℂ)) / (a - Complex.I * ((k : ℂ) + 1))) *
              (H_int (k + 1) (a + Complex.I) * H_int k (a + Complex.I)) := by ring
        _ = ((a - Complex.I * (k : ℂ)) / (a - Complex.I * ((k : ℂ) + 1))) *
              B3ExactRHS k (a + Complex.I) := by rw [hB3_kp]
    have hB3_next : H_int (k + 2) a * H_int (k + 1) a = B3ExactRHS (k + 1) a := by
      have hstep : (((k : ℂ) + 2) + Complex.I * a) * (H_int (k + 2) a * H_int (k + 1) a) =
          (2 * (k : ℂ) + 3) * (H_int (k + 1) (a + Complex.I) * H_int (k + 1) a) -
          (((k : ℂ) + 1) - Complex.I * a) * (H_int (k + 1) a * H_int k a) := by
        simp only [Nat.cast_add, Nat.cast_one, show k + 1 + 1 = k + 2 from rfl,
          show k + 1 - 1 = k from rfl] at hmul
        linear_combination hmul
      rw [hH_prod, hB3_k] at hstep
      unfold B3ExactRHS at hstep ⊢
      rw [hexp_shift] at hstep
      have hd_sub1 : a - Complex.I * ((k : ℂ) + 1) ≠ 0 := by
        have h := complex_sub_I_mul_ne_zero ha ((k : ℝ) + 1)
        simpa [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using h
      have hd_sub2 : a - Complex.I * ((k : ℂ) + 2) ≠ 0 := by
        have h := complex_sub_I_mul_ne_zero ha ((k : ℝ) + 2)
        simpa [Complex.ofReal_add, Complex.ofReal_natCast] using h
      have hd_sq1 : a ^ 2 + ((k : ℂ) + 1) ^ 2 ≠ 0 := by
        have h := complex_sq_add_nat_sq_ne_zero ha (k + 1)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hd_sq2 : a ^ 2 + ((k : ℂ) + 2) ^ 2 ≠ 0 := by
        have h := complex_sq_add_nat_sq_ne_zero ha (k + 2)
        simpa [Nat.cast_add] using h
      have hd_shift : (a + Complex.I) ^ 2 + ((k : ℂ) + 1) ^ 2 ≠ 0 := by
        have h := complex_sq_add_nat_sq_ne_zero hap (k + 1)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hcoef_ne : ((k : ℂ) + 2) + Complex.I * a ≠ 0 := by
        have h : ((k : ℂ) + 2) + Complex.I * a = Complex.I * (a - Complex.I * ((k : ℂ) + 2)) := by
          ring_nf; simp only [Complex.I_sq]; ring
        rw [h]
        exact mul_ne_zero Complex.I_ne_zero hd_sub2
      apply mul_left_cancel₀ hcoef_ne
      rw [hstep]
      have hkc : ((k + 1 : ℕ) : ℂ) + 1 = (k : ℂ) + 2 := by push_cast; ring
      rw [hkc]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
      field_simp [hd_sub1, hd_sq1, hd_sq2, hd_shift]
      ring_nf; simp only [hI2, hI3, hI4]; ring
    have hH1_ne : H_int (k + 1) a ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hB3_k
      unfold B3ExactRHS at hB3_k
      have hd_sq1 : a ^ 2 + ((k : ℂ) + 1) ^ 2 ≠ 0 := by
        have h := complex_sq_add_nat_sq_ne_zero ha (k + 1)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hnum : 1 - Complex.exp (2 * a * (Real.pi : ℂ)) = 0 :=
        (div_eq_zero_iff.mp hB3_k.symm).resolve_right hd_sq1
      exact complex_exp_two_pi_ne_one ha (by linear_combination -hnum)
    have hB7 : H_int k a =
        H_int (k + 2) a * ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2)) := by
      have hd_sq1 : a ^ 2 + ((k : ℂ) + 1) ^ 2 ≠ 0 := by
        have h := complex_sq_add_nat_sq_ne_zero ha (k + 1)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hd_sq2 : a ^ 2 + ((k : ℂ) + 2) ^ 2 ≠ 0 := by
        have h := complex_sq_add_nat_sq_ne_zero ha (k + 2)
        simpa [Nat.cast_add] using h
      apply mul_left_cancel₀ hH1_ne
      have h1 : H_int (k + 1) a * H_int k a =
          (1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((k : ℂ) + 1) ^ 2) := hB3_k
      have h2 : H_int (k + 2) a * H_int (k + 1) a =
          (1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((k : ℂ) + 2) ^ 2) := by
        rw [hB3_next]; unfold B3ExactRHS
        rw [show ((k + 1 : ℕ) : ℂ) + 1 = (k : ℂ) + 2 by push_cast; ring]
      calc H_int (k + 1) a * H_int k a
          = (1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((k : ℂ) + 1) ^ 2) := h1
        _ = ((1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((k : ℂ) + 2) ^ 2)) *
              ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2)) := by
            field_simp [hd_sq1, hd_sq2]
        _ = (H_int (k + 2) a * H_int (k + 1) a) *
              ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2)) := by rw [← h2]
        _ = H_int (k + 1) a *
              (H_int (k + 2) a * ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2))) := by
            ring
    have hB8_next : H_int (k + 2) a =
        ((a - Complex.I * ((k : ℂ) + 1)) / (a - Complex.I * ((k : ℂ) + 2))) *
          H_int (k + 1) (a + Complex.I) := by
      simp only [Nat.cast_add, Nat.cast_one, show k + 1 + 1 = k + 2 from rfl,
        show k + 1 - 1 = k from rfl] at hB6
      rw [hB7] at hB6
      have hd_sq1 : a ^ 2 + ((k : ℂ) + 1) ^ 2 ≠ 0 := by
        have h := complex_sq_add_nat_sq_ne_zero ha (k + 1)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hd_sub1 : a - Complex.I * ((k : ℂ) + 1) ≠ 0 := by
        have h := complex_sub_I_mul_ne_zero ha ((k : ℝ) + 1)
        simpa [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using h
      have hd_sub2 : a - Complex.I * ((k : ℂ) + 2) ≠ 0 := by
        have h := complex_sub_I_mul_ne_zero ha ((k : ℝ) + 2)
        simpa [Complex.ofReal_add, Complex.ofReal_natCast] using h
      have h2k3 : (2 * (k : ℂ) + 3) ≠ 0 := by
        have h : (2 * (k : ℝ) + 3 : ℝ) ≠ 0 := by positivity
        exact_mod_cast h
      have hfactor : (((k : ℂ) + 2) + Complex.I * a) +
          (((k : ℂ) + 1) - Complex.I * a) *
            ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2)) =
          (2 * (k : ℂ) + 3) * ((a - Complex.I * ((k : ℂ) + 2)) / (a - Complex.I * ((k : ℂ) + 1))) := by
        field_simp [hd_sq1, hd_sub1]
        ring_nf; simp only [Complex.I_sq]; ring
      have hlin : ((((k : ℂ) + 2) + Complex.I * a) +
          (((k : ℂ) + 1) - Complex.I * a) *
            ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2))) * H_int (k + 2) a =
          (2 * (k : ℂ) + 3) * H_int (k + 1) (a + Complex.I) := by
        linear_combination hB6
      rw [hfactor] at hlin
      have hmul_ne : (2 * (k : ℂ) + 3) *
          ((a - Complex.I * ((k : ℂ) + 2)) / (a - Complex.I * ((k : ℂ) + 1))) ≠ 0 :=
        mul_ne_zero h2k3 (div_ne_zero hd_sub2 hd_sub1)
      apply mul_left_cancel₀ hmul_ne
      rw [hlin]
      field_simp [hd_sub1, hd_sub2]
    refine ⟨hB3_next, ?_⟩
    rw [show ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; ring,
        show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring]
    exact hB8_next

private lemma appendixB_B9 (n : ℕ) {a : ℂ} (ha : a.re ≠ 0) :
    I_int n a = (-a / (a ^ 2 + (n : ℂ) ^ 2)) * H_int (n + 1) a := by
  cases n with
  | zero =>
    have ha0 : a ≠ 0 := by intro hz; apply ha; simp [hz]
    have ha2 : a ^ 2 + 1 ≠ 0 := by simpa using complex_sq_add_nat_sq_ne_zero ha 1
    rw [I_int_zero ha, H_int_one ha]
    push_cast
    field_simp [ha0, ha2]
    ring
  | succ k =>
    have hB5 := appendixB_B5_I (show 1 ≤ k + 1 by omega) a
    have hB3_k := (appendixB_B3_and_B8 k a ha).1
    have hB3_kp := (appendixB_B3_and_B8 (k + 1) a ha).1
    have hd_sq1 : a ^ 2 + ((k : ℂ) + 1) ^ 2 ≠ 0 := by
      have h := complex_sq_add_nat_sq_ne_zero ha (k + 1)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hd_sq2 : a ^ 2 + ((k : ℂ) + 2) ^ 2 ≠ 0 := by
      have h := complex_sq_add_nat_sq_ne_zero ha (k + 2)
      simpa [Nat.cast_add] using h
    have hH1_ne : H_int (k + 1) a ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hB3_k
      unfold B3ExactRHS at hB3_k
      have hnum : 1 - Complex.exp (2 * a * (Real.pi : ℂ)) = 0 :=
        (div_eq_zero_iff.mp hB3_k.symm).resolve_right hd_sq1
      exact complex_exp_two_pi_ne_one ha (by linear_combination -hnum)
    have hB7 : H_int k a =
        H_int (k + 2) a * ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2)) := by
      apply mul_left_cancel₀ hH1_ne
      have h1 : H_int (k + 1) a * H_int k a =
          (1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((k : ℂ) + 1) ^ 2) := hB3_k
      have h2 : H_int (k + 2) a * H_int (k + 1) a =
          (1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((k : ℂ) + 2) ^ 2) := by
        rw [hB3_kp]; unfold B3ExactRHS
        rw [show ((k + 1 : ℕ) : ℂ) + 1 = (k : ℂ) + 2 by push_cast; ring]
      calc H_int (k + 1) a * H_int k a
          = ((1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((k : ℂ) + 2) ^ 2)) *
              ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2)) := by
            rw [h1]; field_simp [hd_sq1, hd_sq2]
        _ = H_int (k + 1) a *
              (H_int (k + 2) a * ((a ^ 2 + ((k : ℂ) + 2) ^ 2) / (a ^ 2 + ((k : ℂ) + 1) ^ 2))) := by
            rw [← h2]; ring
    simp only [show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k from rfl] at hB5
    rw [hB7] at hB5
    have h2k3 : (2 * ((k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
      have h : (2 * ((k + 1 : ℕ) : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      exact_mod_cast h
    apply mul_left_cancel₀ h2k3
    rw [← hB5]
    push_cast
    field_simp [hd_sq1]
    ring

theorem solution_appendix_b_legendre_exponential_integrals_and_errata :
    StatementAppendixBLegendreExponentialIntegralsAndErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(legendrePoly_eval_one_and_neg_one n).1,
      (legendrePoly_eval_one_and_neg_one n).2,
      fun hn => legendrePoly_deriv_diff hn⟩
  · intro a ha
    have ha0 : a ≠ 0 := by intro hz; apply ha; simp [hz]
    exact ⟨complex_sq_add_nat_sq_ne_zero ha, complex_exp_two_pi_ne_one ha,
      H_int_zero ha0, H_int_one ha, I_int_zero ha, I_int_one ha⟩
  · intro n hn a
    exact ⟨appendixB_B4 hn a, appendixB_B5 hn a, appendixB_B6_exact hn a⟩
  · intro n a ha
    obtain ⟨hB3, hB8⟩ := appendixB_B3_and_B8 n a ha
    have hB9 := appendixB_B9 n ha
    have hB9_next := appendixB_B9 (n + 1) ha
    have hB3_next := (appendixB_B3_and_B8 (n + 1) a ha).1
    have hB1 : I_int n a * I_int (n + 1) a = B1RHS n a := by
      rw [hB9, hB9_next]
      calc (-a / (a ^ 2 + (n : ℂ) ^ 2)) * H_int (n + 1) a *
            ((-a / (a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2)) * H_int (n + 2) a)
          = (a ^ 2 / ((a ^ 2 + (n : ℂ) ^ 2) * (a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2))) *
              (H_int (n + 2) a * H_int (n + 1) a) := by
            rw [mul_mul_mul_comm, div_mul_div_comm]; ring
        _ = (a ^ 2 / ((a ^ 2 + (n : ℂ) ^ 2) * (a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2))) *
              B3ExactRHS (n + 1) a := by rw [hB3_next]
        _ = B1RHS n a := by
            unfold B3ExactRHS B1RHS
            rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; ring,
                show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring, div_mul_div_comm]
    have htwo : I_int (n + 2) a =
        I_int n a * ((a ^ 2 + (n : ℂ) ^ 2) / (a ^ 2 + ((n : ℂ) + 3) ^ 2)) := by
      have hB1_next : I_int (n + 1) a * I_int (n + 2) a = B1RHS (n + 1) a := by
        rw [appendixB_B9 (n + 1) ha, appendixB_B9 (n + 2) ha]
        have hB3_n2 := (appendixB_B3_and_B8 (n + 2) a ha).1
        calc (-a / (a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2)) * H_int (n + 2) a *
              ((-a / (a ^ 2 + ((n + 2 : ℕ) : ℂ) ^ 2)) * H_int (n + 3) a)
            = (a ^ 2 / ((a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) * (a ^ 2 + ((n + 2 : ℕ) : ℂ) ^ 2))) *
                (H_int (n + 3) a * H_int (n + 2) a) := by
              rw [mul_mul_mul_comm, div_mul_div_comm]; ring
          _ = (a ^ 2 / ((a ^ 2 + ((n + 1 : ℕ) : ℂ) ^ 2) * (a ^ 2 + ((n + 2 : ℕ) : ℂ) ^ 2))) *
                B3ExactRHS (n + 2) a := by rw [hB3_n2]
          _ = B1RHS (n + 1) a := by
              unfold B3ExactRHS B1RHS
              rw [show ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 2 by push_cast; ring,
                  show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; ring,
                  show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring,
                  show (n : ℂ) + 1 + 2 = (n : ℂ) + 3 by ring,
                  show (n : ℂ) + 2 + 1 = (n : ℂ) + 3 by ring, div_mul_div_comm]
      have ha0 : a ≠ 0 := by intro hz; apply ha; simp [hz]
      have hd0 : a ^ 2 + (n : ℂ) ^ 2 ≠ 0 := complex_sq_add_nat_sq_ne_zero ha n
      have hd1 : a ^ 2 + ((n : ℂ) + 1) ^ 2 ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using complex_sq_add_nat_sq_ne_zero ha (n + 1)
      have hd2 : a ^ 2 + ((n : ℂ) + 2) ^ 2 ≠ 0 := by
        simpa [Nat.cast_add] using complex_sq_add_nat_sq_ne_zero ha (n + 2)
      have hd3 : a ^ 2 + ((n : ℂ) + 3) ^ 2 ≠ 0 := by
        simpa [Nat.cast_add] using complex_sq_add_nat_sq_ne_zero ha (n + 3)
      have hI1_ne : I_int (n + 1) a ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hB1
        unfold B1RHS at hB1
        have hnum : a ^ 2 * (1 - Complex.exp (2 * a * (Real.pi : ℂ))) = 0 :=
          (div_eq_zero_iff.mp hB1.symm).resolve_right (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
        rcases mul_eq_zero.mp hnum with ha2z | hexpz
        · exact ha0 (eq_zero_of_pow_eq_zero ha2z)
        · exact complex_exp_two_pi_ne_one ha (by linear_combination -hexpz)
      apply mul_left_cancel₀ hI1_ne
      rw [hB1_next]
      have hcomm : I_int (n + 1) a * (I_int n a * ((a ^ 2 + (n : ℂ) ^ 2) / (a ^ 2 + ((n : ℂ) + 3) ^ 2))) =
          (I_int n a * I_int (n + 1) a) * ((a ^ 2 + (n : ℂ) ^ 2) / (a ^ 2 + ((n : ℂ) + 3) ^ 2)) := by
        ring
      rw [hcomm, hB1]
      unfold B1RHS
      rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; ring,
          show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring,
          show (n : ℂ) + 1 + 2 = (n : ℂ) + 3 by ring]
      field_simp [hd0, hd1, hd2, hd3]
    exact ⟨hB3, hB8, hB9, hB1, htwo⟩
  · -- Part 5: Verbatim errata audit of Eq. (B.3) and Eq. (B.6)
    have hexp4 : 1 - Complex.exp (2 * (2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
      have h := complex_exp_two_pi_ne_one (a := (2 : ℂ)) (by norm_num)
      intro hz; exact h (by linear_combination -hz)
    refine ⟨?_, ?_, ?_⟩
    · unfold B3PrintedRHS B3ExactRHS
      intro heq
      have hmul : (1 - Complex.exp (2 * (2 : ℂ) * (Real.pi : ℂ))) * ((2 : ℂ) ^ 2 + 1) =
          (1 - Complex.exp (2 * (2 : ℂ) * (Real.pi : ℂ))) * ((2 : ℂ) ^ 0 + 1) := by
        have h1 : (2 : ℂ) ^ 0 + ((0 : ℕ) + 1 : ℂ) ^ 2 = (2 : ℂ) ^ 0 + 1 := by norm_num
        have h2 : (2 : ℂ) ^ 2 + ((0 : ℕ) + 1 : ℂ) ^ 2 = (2 : ℂ) ^ 2 + 1 := by norm_num
        rw [h1, h2] at heq
        have hd1 : (2 : ℂ) ^ 0 + 1 ≠ 0 := by norm_num
        have hd2 : (2 : ℂ) ^ 2 + 1 ≠ 0 := by norm_num
        exact (div_eq_div_iff hd1 hd2).mp heq
      have h52 := mul_left_cancel₀ hexp4 hmul
      norm_num at h52
    · unfold B3PrintedRHS B3ExactRHS
      intro heq
      have hmul : (1 - Complex.exp (2 * (2 : ℂ) * (Real.pi : ℂ))) * ((2 : ℂ) ^ 2 + 4) =
          (1 - Complex.exp (2 * (2 : ℂ) * (Real.pi : ℂ))) * ((2 : ℂ) ^ 1 + 4) := by
        have h1 : (2 : ℂ) ^ 1 + ((1 : ℕ) + 1 : ℂ) ^ 2 = (2 : ℂ) ^ 1 + 4 := by norm_num
        have h2 : (2 : ℂ) ^ 2 + ((1 : ℕ) + 1 : ℂ) ^ 2 = (2 : ℂ) ^ 2 + 4 := by norm_num
        rw [h1, h2] at heq
        have hd1 : (2 : ℂ) ^ 1 + 4 ≠ 0 := by norm_num
        have hd2 : (2 : ℂ) ^ 2 + 4 ≠ 0 := by norm_num
        exact (div_eq_div_iff hd1 hd2).mp heq
      have h86 := mul_left_cancel₀ hexp4 hmul
      norm_num at h86
    · intro n hn a ha heq
      rw [appendixB_B6_exact hn a] at heq
      have h2n1 : (2 * (n : ℂ) + 1) ≠ 0 := by
        have h : (2 * (n : ℝ) + 1 : ℝ) ≠ 0 := by positivity
        exact_mod_cast h
      have hH_zero : H_int n (a + Complex.I) = 0 := by
        have hsub : ((2 * (n : ℂ) + 1) / 2) * H_int n (a + Complex.I) = 0 := by
          linear_combination heq
        exact (mul_eq_zero.mp hsub).resolve_left (div_ne_zero h2n1 (by norm_num))
      have hap : (a + Complex.I).re ≠ 0 := by simpa using ha
      have hB3 := (appendixB_B3_and_B8 n (a + Complex.I) hap).1
      rw [hH_zero, mul_zero] at hB3
      unfold B3ExactRHS at hB3
      have hd : (a + Complex.I) ^ 2 + ((n : ℂ) + 1) ^ 2 ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using complex_sq_add_nat_sq_ne_zero hap (n + 1)
      have hnum : 1 - Complex.exp (2 * (a + Complex.I) * (Real.pi : ℂ)) = 0 :=
        (div_eq_zero_iff.mp hB3.symm).resolve_right hd
      exact complex_exp_two_pi_ne_one hap (by linear_combination -hnum)

/-! ## Theorem 3: Linear Turing spectrum, balanced kernel, Hopf curves, and spectrum audit -/

theorem solution_turing_spectrum_balanced_kernel_and_hopf_curves :
    StatementTuringSpectrumBalancedKernelAndHopfCurves := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Balanced kernel w_0 = G_0(0) and wizard-hat sign condition
    intro J₁ J₂ σ₁ σ₂ τ₀ c hσ₁ hσ₂
    have hmode : modeKernelG 0 J₁ J₂ σ₁ σ₂ τ₀ c 0 = (kernelBalanceW0 J₁ J₂ σ₁ σ₂ : ℂ) := by
      unfold modeKernelG modeKernelH kernelBalanceW0
      simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one, zero_div, add_zero]
      have ha₁ : (-(1 / (σ₁ : ℂ))).re ≠ 0 := by
        rw [show -(1 / (σ₁ : ℂ)) = ((-(1 / σ₁) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        exact neg_ne_zero.mpr (one_div_ne_zero hσ₁.ne')
      have ha₂ : (-(1 / (σ₂ : ℂ))).re ≠ 0 := by
        rw [show -(1 / (σ₂ : ℂ)) = ((-(1 / σ₂) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        exact neg_ne_zero.mpr (one_div_ne_zero hσ₂.ne')
      rw [I_int_zero ha₁, I_int_zero ha₂]
      have hexp1 : Complex.exp (-(1 / (σ₁ : ℂ)) * (Real.pi : ℂ)) = (Real.exp (-Real.pi / σ₁) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (-(1 / (σ₂ : ℂ)) * (Real.pi : ℂ)) = (Real.exp (-Real.pi / σ₂) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp1, hexp2]
      push_cast
      ring
    set c₁ : ℝ := (1 + Real.exp (-Real.pi / σ₁)) / ((1 / σ₁) ^ 2 + 1)
    set c₂ : ℝ := (1 + Real.exp (-Real.pi / σ₂)) / ((1 / σ₂) ^ 2 + 1)
    have hc₁ : 0 < c₁ := by positivity
    have hc₂ : 0 < c₂ := by positivity
    have hiff : kernelBalanceW0 J₁ J₂ σ₁ σ₂ = 0 ↔ J₂ = -J₁ * (c₁ / c₂) := by
      unfold kernelBalanceW0
      have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      change 2 * Real.pi * (J₁ * c₁ + J₂ * c₂) = 0 ↔ J₂ = -J₁ * (c₁ / c₂)
      constructor
      · intro h0
        have hsum : J₁ * c₁ + J₂ * c₂ = 0 := (mul_eq_zero.mp h0).resolve_left h2pi
        have hmul : J₂ * c₂ = -J₁ * c₁ := by linarith
        field_simp [hc₂.ne']
        linarith
      · intro hJ₂
        rw [hJ₂]
        have : J₁ * c₁ + -J₁ * (c₁ / c₂) * c₂ = 0 := by field_simp [hc₂.ne']; ring
        rw [this, mul_zero]
    refine ⟨hmode, hiff, ?_⟩
    intro hbal hJ₁
    rw [hiff.mp hbal]
    have hrat : 0 < c₁ / c₂ := div_pos hc₁ hc₂
    have hsq : 0 < J₁ ^ 2 := sq_pos_of_ne_zero hJ₁
    nlinarith
  · -- Part 2: Unique homogeneous equilibrium for balanced kernel & contraction regime
    intro α β δ w₀ hα hβ
    refine ⟨?_, ?_⟩
    · intro hw₀ u; rw [hw₀, zero_mul]
    · intro hlip u₁ u₂ hu₁ hu₂
      by_contra hne
      have hpos : 0 < |u₁ - u₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hdiff : |u₁ - u₂| = |w₀| * |sigmoidRate α β δ u₁ - sigmoidRate α β δ u₂| := by
        calc |u₁ - u₂| = |w₀ * sigmoidRate α β δ u₁ - w₀ * sigmoidRate α β δ u₂| := by
              rw [← hu₁, ← hu₂]
          _ = |w₀ * (sigmoidRate α β δ u₁ - sigmoidRate α β δ u₂)| := by ring_nf
          _ = |w₀| * |sigmoidRate α β δ u₁ - sigmoidRate α β δ u₂| := abs_mul _ _
      have hle := @sigmoidRate_lipschitz α β δ hα hβ u₁ u₂
      have hbound : |u₁ - u₂| ≤ |w₀| * (α * β / 4) * |u₁ - u₂| := by
        calc |u₁ - u₂| = |w₀| * |sigmoidRate α β δ u₁ - sigmoidRate α β δ u₂| := hdiff
          _ ≤ |w₀| * ((α * β / 4) * |u₁ - u₂|) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = |w₀| * (α * β / 4) * |u₁ - u₂| := by ring
      nlinarith
  · -- Part 3: Diagonal spherical-harmonic resolvent (Theorem 3)
    intro κ Gn μ y hE
    refine ⟨?_, ?_⟩
    · intro q
      constructor
      · intro h; exact (eq_div_iff_mul_eq hE).mpr (by rw [mul_comm]; exact h)
      · intro h; rw [h, mul_div_cancel₀ _ hE]
    · intro hG0; unfold resolventQ; rw [hG0, zero_div]
  · -- Part 4: Zero-delay no-Hopf theorem
    intro κ wn lam hE
    unfold charEqE at hE
    have hlam : lam = ((-1 + κ * wn : ℝ) : ℂ) := by
      push_cast; linear_combination hE
    refine ⟨hlam, ?_, ?_⟩
    · rw [hlam]; exact Complex.ofReal_im _
    · intro ω hω hHopf
      unfold charEqE at hHopf
      have him := congrArg Complex.im hHopf
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.zero_im,
        zero_mul, one_mul, mul_zero, add_zero, sub_zero] at him
      exact hω (by linarith)
  · -- Part 5: Small-coupling right-half-plane stability region
    intro κ Gn lam hre hlt hE
    unfold charEqE at hE
    have heq : lam + 1 = κ * Gn lam := sub_eq_zero.mp hE
    have hre_ge : 1 ≤ (lam + 1).re := by simp; linarith
    have hnorm_ge : 1 ≤ ‖lam + 1‖ := le_trans hre_ge (Complex.re_le_norm (lam + 1))
    rw [heq] at hnorm_ge
    linarith
  · -- Part 6: Fold line (23) and Cramer parametric Hopf curve (24)
    intro κ J₁ J₂ ω h₁ h₂
    refine ⟨?_, ?_⟩
    · intro hh₁ hh₂
      unfold charEqE
      constructor
      · intro h0
        have hre := congrArg Complex.re h0
        simp only [zero_add, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, hh₁, hh₂,
          mul_zero] at hre
        linarith
      · intro hlin
        apply Complex.ext
        · simp only [zero_add, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, hh₁, hh₂,
            mul_zero]
          linarith
        · simp only [zero_add, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, hh₁, hh₂,
            mul_zero, sub_zero]
    · intro hdet
      unfold hopfMatrixDet at hdet
      unfold charEqE hopfCurveKJ1 hopfCurveKJ2 hopfMatrixDet
      constructor
      · intro h0
        have hre := congrArg Complex.re h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
          zero_mul, one_mul, mul_zero, add_zero, sub_zero] at hre him
        have heq1 : κ * J₁ * h₁.re + κ * J₂ * h₂.re = 1 := by linarith
        have heq2 : κ * J₁ * h₁.im + κ * J₂ * h₂.im = ω := by linarith
        constructor
        · rw [eq_div_iff hdet]; linear_combination h₂.im * heq1 - h₂.re * heq2
        · rw [eq_div_iff hdet]; linear_combination h₁.re * heq2 - h₁.im * heq1
      · rintro ⟨hk1, hk2⟩
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
            zero_mul, mul_zero, sub_zero]
          have h1 : κ * J₁ = (h₂.im - ω * h₂.re) / (h₁.re * h₂.im - h₂.re * h₁.im) := hk1
          have h2 : κ * J₂ = (ω * h₁.re - h₁.im) / (h₁.re * h₂.im - h₂.re * h₁.im) := hk2
          have hlin : κ * (J₁ * h₁.re + J₂ * h₂.re) = 1 := by
            calc κ * (J₁ * h₁.re + J₂ * h₂.re)
                = (κ * J₁) * h₁.re + (κ * J₂) * h₂.re := by ring
              _ = ((h₂.im - ω * h₂.re) / (h₁.re * h₂.im - h₂.re * h₁.im)) * h₁.re +
                  ((ω * h₁.re - h₁.im) / (h₁.re * h₂.im - h₂.re * h₁.im)) * h₂.re := by
                  rw [h1, h2]
              _ = ((h₂.im - ω * h₂.re) * h₁.re + (ω * h₁.re - h₁.im) * h₂.re) /
                  (h₁.re * h₂.im - h₂.re * h₁.im) := by
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
              _ = 1 := by rw [div_eq_one_iff_eq hdet]; ring
          linarith
        · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
            zero_mul, one_mul, mul_zero, add_zero]
          have h1 : κ * J₁ = (h₂.im - ω * h₂.re) / (h₁.re * h₂.im - h₂.re * h₁.im) := hk1
          have h2 : κ * J₂ = (ω * h₁.re - h₁.im) / (h₁.re * h₂.im - h₂.re * h₁.im) := hk2
          have hlin : κ * (J₁ * h₁.im + J₂ * h₂.im) = ω := by
            calc κ * (J₁ * h₁.im + J₂ * h₂.im)
                = (κ * J₁) * h₁.im + (κ * J₂) * h₂.im := by ring
              _ = ((h₂.im - ω * h₂.re) / (h₁.re * h₂.im - h₂.re * h₁.im)) * h₁.im +
                  ((ω * h₁.re - h₁.im) / (h₁.re * h₂.im - h₂.re * h₁.im)) * h₂.im := by
                  rw [h1, h2]
              _ = ((h₂.im - ω * h₂.re) * h₁.im + (ω * h₁.re - h₁.im) * h₂.im) /
                  (h₁.re * h₂.im - h₂.re * h₁.im) := by
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
              _ = ω := by rw [div_eq_iff hdet]; ring
          linarith
  · -- Part 7: Section 3.1 spectrum intersection erratum
    intro σp ω hω hmem
    refine ⟨?_, Or.inl hmem, ?_⟩
    · intro hcap
      have heq : Complex.I * (ω : ℂ) = -1 := Set.mem_singleton_iff.mp hcap.2
      have him := congrArg Complex.im heq
      simp at him
      exact hω him
    · intro _ hcap
      have heq : (0 : ℂ) = -1 := Set.mem_singleton_iff.mp hcap.2
      norm_num at heq

/-! ## Theorem 4: Spherical harmonics, Gaunt integrals, 5 normal-form coeffs & Eq. `(C.14b)` audit -/

private lemma integral_exp_int_I_two_pi (k : ℤ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ))) =
      if k = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hz : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Complex.exp ((k : ℂ) * Complex.I * (s : ℂ)) / ((k : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ))) φ := by
      intro φ _
      have h := (hasDerivAt_complex_exp_mul ((k : ℂ) * Complex.I) φ).div_const ((k : ℂ) * Complex.I)
      refine h.congr_deriv ?_; field_simp [hz]
    have hint : IntervalIntegrable
        (fun φ : ℝ => Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp]
    simp

private lemma integral_cos_pow_sin_zero_pi (k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ k * Real.sin θ) =
      (1 - (-1 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => -((Real.cos t) ^ (k + 1) / ((k : ℝ) + 1)))
        ((Real.cos θ) ^ k * Real.sin θ) θ := by
    intro θ _
    have h1 := ((Real.hasDerivAt_cos θ).pow (k + 1)).div_const ((k : ℝ) + 1)
    have h2 := h1.neg
    refine h2.congr_deriv ?_
    push_cast
    field_simp [hk]
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.cos θ) ^ k * Real.sin θ)
      MeasureTheory.volume 0 Real.pi :=
    ((Real.continuous_cos.pow k).mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.cos_pi, Real.cos_zero,
      one_pow]
  ring

private lemma sphereInt_of_real_indep_phi (g : ℝ → ℝ) :
    sphereInt (fun θ _ => (g θ : ℂ)) =
      (2 * (Real.pi : ℂ)) * (((∫ θ in (0 : ℝ)..Real.pi, g θ * Real.sin θ) : ℝ) : ℂ) := by
  unfold sphereInt
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hrew : (fun θ : ℝ => ((2 * Real.pi : ℝ) : ℂ) * (g θ : ℂ) * (Real.sin θ : ℂ)) =
      fun θ : ℝ => (2 * (Real.pi : ℂ)) * (((g θ * Real.sin θ) : ℝ) : ℂ) := by
    ext θ; push_cast; ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

private lemma star_cexp_I_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private lemma star_cexp_neg_I_mul_real (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private lemma star_cexp_two_I_mul_real (r : ℝ) :
    star (Complex.exp (2 * Complex.I * (r : ℂ))) = Complex.exp (-2 * Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private lemma star_cexp_neg_two_I_mul_real (r : ℝ) :
    star (Complex.exp (-2 * Complex.I * (r : ℂ))) = Complex.exp (2 * Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private lemma integral_cos_even_sin_0 :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 2 := by
  have h := integral_cos_pow_sin_zero_pi 0
  have h1 : (fun θ : ℝ => Real.cos θ ^ 0 * Real.sin θ) = Real.sin := by
    ext θ; simp
  rw [h1] at h
  rw [h]; norm_num

private lemma integral_cos_even_sin_2 :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ) = 2 / 3 := by
  have h := integral_cos_pow_sin_zero_pi 2
  norm_num at h; exact h

private lemma integral_cos_even_sin_4 :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 4 * Real.sin θ) = 2 / 5 := by
  have h := integral_cos_pow_sin_zero_pi 4
  norm_num at h; exact h

private lemma integral_poly_cos_sin (a b c : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ ^ 2 + c * Real.cos θ ^ 4) * Real.sin θ) =
      2 * a + (2 / 3) * b + (2 / 5) * c := by
  have h0 : IntervalIntegrable (fun θ : ℝ => a * Real.sin θ) MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ => b * (Real.cos θ ^ 2 * Real.sin θ)) MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul ((Real.continuous_cos.pow 2).mul Real.continuous_sin)).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun θ : ℝ => c * (Real.cos θ ^ 4 * Real.sin θ)) MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul ((Real.continuous_cos.pow 4).mul Real.continuous_sin)).intervalIntegrable _ _
  have hrew : (fun θ : ℝ => (a + b * Real.cos θ ^ 2 + c * Real.cos θ ^ 4) * Real.sin θ) =
      fun θ : ℝ => (a * Real.sin θ + b * (Real.cos θ ^ 2 * Real.sin θ)) +
        c * (Real.cos θ ^ 4 * Real.sin θ) := by
    ext θ; ring
  rw [hrew, intervalIntegral.integral_add (h0.add h2) h4, intervalIntegral.integral_add h0 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_even_sin_0, integral_cos_even_sin_2, integral_cos_even_sin_4]
  ring

theorem solution_normal_form_coefficients_gaunt_integrals_and_c14b_erratum :
    StatementNormalFormCoefficientsGauntIntegralsAndC14bErratum := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  -- Key real sqrt product identities
  have hsq_4pi : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hsq_16pi : Real.sqrt (16 * Real.pi) = 4 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; norm_num
  -- Part 1: Conjugation symmetries and pointwise product decompositions
  have hpart1 : ∀ θ φ : ℝ,
      Y1m1 θ φ = -star (Y1p1 θ φ) ∧
      Y2m1 θ φ = -star (Y2p1 θ φ) ∧
      Y2m2 θ φ = star (Y2p2 θ φ) ∧
      Y00 θ φ * Y00 θ φ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ ∧
      Y1m1 θ φ * Y1m1 θ φ = ((Real.sqrt (3 / (10 * Real.pi)) : ℝ) : ℂ) * Y2m2 θ φ ∧
      Y1m1 θ φ * star (Y1m1 θ φ) =
        ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ -
        ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) * Y20 θ φ ∧
      Y10 θ φ * Y10 θ φ =
        ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ +
        ((1 / Real.sqrt (5 * Real.pi) : ℝ) : ℂ) * Y20 θ φ ∧
      Y10 θ φ * star (Y1p1 θ φ) =
        ((-(Real.sqrt (3 / (20 * Real.pi))) : ℝ) : ℂ) * Y2m1 θ φ ∧
      Y1p1 θ φ * Y1m1 θ φ =
        ((-(1 / (2 * Real.sqrt Real.pi)) : ℝ) : ℂ) * Y00 θ φ +
        ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) * Y20 θ φ := by
    intro θ φ
    have hconj1 : Y1m1 θ φ = -star (Y1p1 θ φ) := by
      unfold Y1m1 Y1p1
      rw [star_mul', star_cexp_I_mul_real, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hconj2 : Y2m1 θ φ = -star (Y2p1 θ φ) := by
      unfold Y2m1 Y2p1
      rw [star_mul', star_cexp_I_mul_real, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hconj3 : Y2m2 θ φ = star (Y2p2 θ φ) := by
      unfold Y2m2 Y2p2
      rw [star_mul', star_cexp_two_I_mul_real, Complex.star_def, Complex.conj_ofReal]
    have hprod00 : Y00 θ φ * Y00 θ φ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ := by
      unfold Y00; rw [hsq_4pi]
    have hprod_1m1 : Y1m1 θ φ * Y1m1 θ φ = ((Real.sqrt (3 / (10 * Real.pi)) : ℝ) : ℂ) * Y2m2 θ φ := by
      unfold Y1m1 Y2m2
      have hcoef : Real.sqrt (3 / (8 * Real.pi)) * Real.sqrt (3 / (8 * Real.pi)) =
          Real.sqrt (3 / (10 * Real.pi)) * Real.sqrt (15 / (32 * Real.pi)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hpi.ne']; ring
      have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) =
          Complex.exp (-2 * Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) *
            (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
          = (((Real.sqrt (3 / (8 * Real.pi)) * Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ ^ 2 : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by
            push_cast; ring
        _ = ((Real.sqrt (3 / (10 * Real.pi)) : ℝ) : ℂ) *
              (((Real.sqrt (15 / (32 * Real.pi)) * Real.sin θ ^ 2 : ℝ) : ℂ) *
                Complex.exp (-2 * Complex.I * (φ : ℂ))) := by
            rw [hcoef, hexp]; push_cast; ring
    have hprod_1m1_abs : Y1m1 θ φ * star (Y1m1 θ φ) =
        ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ -
        ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) * Y20 θ φ := by
      unfold Y1m1 Y00 Y20
      rw [star_mul', star_cexp_neg_I_mul_real, Complex.star_def, Complex.conj_ofReal]
      have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hreal : (Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ) ^ 2 =
          (1 / (2 * Real.sqrt Real.pi)) * (1 / Real.sqrt (4 * Real.pi)) -
          (1 / (2 * Real.sqrt (5 * Real.pi))) * (Real.sqrt (5 / (16 * Real.pi)) * (3 * Real.cos θ ^ 2 - 1)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sin_sq, hsq_4pi,
            Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), hsq_16pi,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
        have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
        have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
        have h50 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
        field_simp [hpi.ne', hpi0, h50]
        nlinarith [hsqpi, hsq5]
      calc (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) *
            (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
          = (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by
            push_cast; ring
        _ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * ((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) -
            ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) *
              ((Real.sqrt (5 / (16 * Real.pi)) * (3 * Real.cos θ ^ 2 - 1) : ℝ) : ℂ) := by
            rw [hexp, mul_one, hreal]; push_cast; ring
    have hprod_10 : Y10 θ φ * Y10 θ φ =
        ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ +
        ((1 / Real.sqrt (5 * Real.pi) : ℝ) : ℂ) * Y20 θ φ := by
      unfold Y10 Y00 Y20
      have hreal : (Real.sqrt (3 / (4 * Real.pi)) * Real.cos θ) ^ 2 =
          (1 / (2 * Real.sqrt Real.pi)) * (1 / Real.sqrt (4 * Real.pi)) +
          (1 / Real.sqrt (5 * Real.pi)) * (Real.sqrt (5 / (16 * Real.pi)) * (3 * Real.cos θ ^ 2 - 1)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hsq_4pi,
            Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), hsq_16pi,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
        have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
        have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
        have h50 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
        field_simp [hpi.ne', hpi0, h50]
        nlinarith [hsqpi, hsq5]
      have hC : (((Real.sqrt (3 / (4 * Real.pi)) * Real.cos θ : ℝ) : ℂ) *
          ((Real.sqrt (3 / (4 * Real.pi)) * Real.cos θ : ℝ) : ℂ)) =
          (((Real.sqrt (3 / (4 * Real.pi)) * Real.cos θ) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hC, hreal]; push_cast; ring
    have hprod_10_1p1 : Y10 θ φ * star (Y1p1 θ φ) =
        ((-(Real.sqrt (3 / (20 * Real.pi))) : ℝ) : ℂ) * Y2m1 θ φ := by
      unfold Y10 Y1p1 Y2m1
      rw [star_mul', star_cexp_I_mul_real, Complex.star_def, Complex.conj_ofReal]
      have hcoef : Real.sqrt (3 / (4 * Real.pi)) * Real.sqrt (3 / (8 * Real.pi)) =
          Real.sqrt (3 / (20 * Real.pi)) * Real.sqrt (15 / (8 * Real.pi)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hpi.ne']; ring
      calc ((Real.sqrt (3 / (4 * Real.pi)) * Real.cos θ : ℝ) : ℂ) *
            (((-(Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
          = ((-(Real.sqrt (3 / (4 * Real.pi)) * Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ * Real.cos θ) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (φ : ℂ)) := by push_cast; ring
        _ = ((-(Real.sqrt (3 / (20 * Real.pi))) : ℝ) : ℂ) *
              (((Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (φ : ℂ))) := by
            rw [hcoef]; push_cast; ring
    have hprod_1p1_1m1 : Y1p1 θ φ * Y1m1 θ φ =
        ((-(1 / (2 * Real.sqrt Real.pi)) : ℝ) : ℂ) * Y00 θ φ +
        ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) * Y20 θ φ := by
      have hrel : Y1p1 θ φ = -star (Y1m1 θ φ) := by
        rw [hconj1, star_neg, star_star, neg_neg]
      rw [hrel, neg_mul, mul_comm, hprod_1m1_abs]
      push_cast; ring
    exact ⟨hconj1, hconj2, hconj3, hprod00, hprod_1m1, hprod_1m1_abs, hprod_10,
      hprod_10_1p1, hprod_1p1_1m1⟩
  -- Part 2: Exact S^2 orthonormality and quartic Gaunt integrals
  have hY00_norm : sphereInt (fun θ φ => Y00 θ φ * star (Y00 θ φ)) = 1 := by
    have hrew : (fun θ φ => Y00 θ φ * star (Y00 θ φ)) = fun θ _ => (((1 / (4 * Real.pi) : ℝ) : ℂ)) := by
      ext θ φ; unfold Y00
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    rw [hrew, sphereInt_of_real_indep_phi]
    have hi := integral_poly_cos_sin (1 / (4 * Real.pi)) 0 0
    simp only [zero_mul, add_zero] at hi
    rw [hi]; push_cast; field_simp [hpiC]; ring
  have hY10_norm : sphereInt (fun θ φ => Y10 θ φ * star (Y10 θ φ)) = 1 := by
    have hrew : (fun θ φ => Y10 θ φ * star (Y10 θ φ)) =
        fun θ _ => ((((0 : ℝ) + (3 / (4 * Real.pi)) * Real.cos θ ^ 2 + 0 * Real.cos θ ^ 4 : ℝ) : ℂ)) := by
      ext θ φ; unfold Y10
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt (3 / (4 * Real.pi)) * Real.sqrt (3 / (4 * Real.pi)) = 3 / (4 * Real.pi) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [hsq]
    rw [hrew, sphereInt_of_real_indep_phi, integral_poly_cos_sin]
    push_cast; field_simp [hpiC]; ring
  have hY1m1_norm : sphereInt (fun θ φ => Y1m1 θ φ * star (Y1m1 θ φ)) = 1 := by
    have hrew : (fun θ φ => Y1m1 θ φ * star (Y1m1 θ φ)) =
        fun θ _ => ((((3 / (8 * Real.pi)) + (-(3 / (8 * Real.pi))) * Real.cos θ ^ 2 +
          0 * Real.cos θ ^ 4 : ℝ) : ℂ)) := by
      ext θ φ; unfold Y1m1
      rw [star_mul', star_cexp_neg_I_mul_real, Complex.star_def, Complex.conj_ofReal]
      have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hreal : (Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ) ^ 2 =
          3 / (8 * Real.pi) + -(3 / (8 * Real.pi)) * Real.cos θ ^ 2 + 0 * Real.cos θ ^ 4 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sin_sq]; ring
      calc (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) *
            (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
          = (((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by
            push_cast; ring
        _ = _ := by rw [hexp, mul_one, hreal]
    rw [hrew, sphereInt_of_real_indep_phi, integral_poly_cos_sin]
    push_cast; field_simp [hpiC]; ring
  have hY20_norm : sphereInt (fun θ φ => Y20 θ φ * star (Y20 θ φ)) = 1 := by
    have hrew : (fun θ φ => Y20 θ φ * star (Y20 θ φ)) =
        fun θ _ => ((((5 / (16 * Real.pi)) + (-(30 / (16 * Real.pi))) * Real.cos θ ^ 2 +
          (45 / (16 * Real.pi)) * Real.cos θ ^ 4 : ℝ) : ℂ)) := by
      ext θ φ; unfold Y20
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt (5 / (16 * Real.pi)) * Real.sqrt (5 / (16 * Real.pi)) = 5 / (16 * Real.pi) :=
        Real.mul_self_sqrt (by positivity)
      calc (Real.sqrt (5 / (16 * Real.pi)) * (3 * Real.cos θ ^ 2 - 1)) *
            (Real.sqrt (5 / (16 * Real.pi)) * (3 * Real.cos θ ^ 2 - 1))
          = (Real.sqrt (5 / (16 * Real.pi)) * Real.sqrt (5 / (16 * Real.pi))) *
              (3 * Real.cos θ ^ 2 - 1) ^ 2 := by ring
        _ = _ := by rw [hsq]; ring
    rw [hrew, sphereInt_of_real_indep_phi, integral_poly_cos_sin]
    push_cast; field_simp [hpiC]; ring
  have hY2m1_norm : sphereInt (fun θ φ => Y2m1 θ φ * star (Y2m1 θ φ)) = 1 := by
    have hrew : (fun θ φ => Y2m1 θ φ * star (Y2m1 θ φ)) =
        fun θ _ => ((((0 : ℝ) + (15 / (8 * Real.pi)) * Real.cos θ ^ 2 +
          (-(15 / (8 * Real.pi))) * Real.cos θ ^ 4 : ℝ) : ℂ)) := by
      ext θ φ; unfold Y2m1
      rw [star_mul', star_cexp_neg_I_mul_real, Complex.star_def, Complex.conj_ofReal]
      have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hreal : (Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ) ^ 2 =
          0 + (15 / (8 * Real.pi)) * Real.cos θ ^ 2 + (-(15 / (8 * Real.pi))) * Real.cos θ ^ 4 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sin_sq]; ring
      calc (((Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (φ : ℂ))) *
            (((Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (φ : ℂ)))
          = (((Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by
            push_cast; ring
        _ = _ := by rw [hexp, mul_one, hreal]
    rw [hrew, sphereInt_of_real_indep_phi, integral_poly_cos_sin]
    push_cast; field_simp [hpiC]; ring
  have hY2m2_norm : sphereInt (fun θ φ => Y2m2 θ φ * star (Y2m2 θ φ)) = 1 := by
    have hrew : (fun θ φ => Y2m2 θ φ * star (Y2m2 θ φ)) =
        fun θ _ => ((((15 / (32 * Real.pi)) + (-(30 / (32 * Real.pi))) * Real.cos θ ^ 2 +
          (15 / (32 * Real.pi)) * Real.cos θ ^ 4 : ℝ) : ℂ)) := by
      ext θ φ; unfold Y2m2
      rw [star_mul', star_cexp_neg_two_I_mul_real, Complex.star_def, Complex.conj_ofReal]
      have hexp : Complex.exp (-2 * Complex.I * (φ : ℂ)) * Complex.exp (2 * Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hreal : (Real.sqrt (15 / (32 * Real.pi)) * Real.sin θ ^ 2) ^ 2 =
          15 / (32 * Real.pi) + -(30 / (32 * Real.pi)) * Real.cos θ ^ 2 +
          (15 / (32 * Real.pi)) * Real.cos θ ^ 4 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sin_sq]; ring
      calc (((Real.sqrt (15 / (32 * Real.pi)) * Real.sin θ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-2 * Complex.I * (φ : ℂ))) *
            (((Real.sqrt (15 / (32 * Real.pi)) * Real.sin θ ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Complex.I * (φ : ℂ)))
          = (((Real.sqrt (15 / (32 * Real.pi)) * Real.sin θ ^ 2) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-2 * Complex.I * (φ : ℂ)) * Complex.exp (2 * Complex.I * (φ : ℂ))) := by
            push_cast; ring
        _ = _ := by rw [hexp, mul_one, hreal]
    rw [hrew, sphereInt_of_real_indep_phi, integral_poly_cos_sin]
    push_cast; field_simp [hpiC]; ring
  have hY00_Y20_orth : sphereInt (fun θ φ => Y00 θ φ * star (Y20 θ φ)) = 0 := by
    have hrew : (fun θ φ => Y00 θ φ * star (Y20 θ φ)) =
        fun θ _ => (((( -(1 / Real.sqrt (4 * Real.pi) * Real.sqrt (5 / (16 * Real.pi))) +
          (3 * (1 / Real.sqrt (4 * Real.pi) * Real.sqrt (5 / (16 * Real.pi)))) * Real.cos θ ^ 2 +
          0 * Real.cos θ ^ 4) : ℝ) : ℂ)) := by
      ext θ φ; unfold Y00 Y20
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; ring
    rw [hrew, sphereInt_of_real_indep_phi, integral_poly_cos_sin]
    push_cast; ring
  have hY20_Y00_orth : sphereInt (fun θ φ => Y20 θ φ * star (Y00 θ φ)) = 0 := by
    have hrew : (fun θ φ => Y20 θ φ * star (Y00 θ φ)) = fun θ φ => Y00 θ φ * star (Y20 θ φ) := by
      ext θ φ; unfold Y00 Y20
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hrew, hY00_Y20_orth]
  have hY10_1p1_00_zero : sphereInt (fun θ φ => Y10 θ φ * star (Y1p1 θ φ) * star (Y00 θ φ)) = 0 := by
    unfold sphereInt
    have hinner : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Y10 θ φ * star (Y1p1 θ φ) * star (Y00 θ φ)) = 0 := by
      intro θ
      have hrew : (fun φ : ℝ => Y10 θ φ * star (Y1p1 θ φ) * star (Y00 θ φ)) =
          fun φ : ℝ => (((-(Real.sqrt (3 / (20 * Real.pi))) : ℝ) : ℂ) *
            ((Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ : ℝ) : ℂ) * star (Y00 θ 0)) *
            Complex.exp (((-1 : ℤ) : ℂ) * Complex.I * (φ : ℂ)) := by
        ext φ
        rw [(hpart1 θ φ).2.2.2.2.2.2.2.1]
        unfold Y2m1 Y00
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_I_two_pi (-1)]
      simp
    simp_rw [hinner, zero_mul, intervalIntegral.integral_zero]
  have hQ00 : sphereInt (fun θ φ => Y00 θ φ * Y00 θ φ * star (Y00 θ φ) * star (Y00 θ φ)) =
      1 / (4 * (Real.pi : ℂ)) := by
    have hrew : (fun θ φ => Y00 θ φ * Y00 θ φ * star (Y00 θ φ) * star (Y00 θ φ)) =
        fun θ φ => (1 / (4 * (Real.pi : ℂ))) * (Y00 θ φ * star (Y00 θ φ)) := by
      ext θ φ
      have h1 := (hpart1 θ φ).2.2.2.1
      have hsq : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) ^ 2 = 1 / (4 * (Real.pi : ℂ)) := by
        rw [← Complex.ofReal_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hpi.le]
        push_cast; ring
      calc Y00 θ φ * Y00 θ φ * star (Y00 θ φ) * star (Y00 θ φ)
          = (Y00 θ φ * Y00 θ φ) * star (Y00 θ φ * Y00 θ φ) := by rw [star_mul']; ring
        _ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) ^ 2 * (Y00 θ φ * star (Y00 θ φ)) := by
            rw [h1, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
        _ = (1 / (4 * (Real.pi : ℂ))) * (Y00 θ φ * star (Y00 θ φ)) := by rw [hsq]
    rw [hrew]
    unfold sphereInt at hY00_norm ⊢
    simp_rw [intervalIntegral.integral_const_mul, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hY00_norm, mul_one]
  have hQ01 : sphereInt (fun θ φ => Y00 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y00 θ φ)) =
      1 / (4 * (Real.pi : ℂ)) := by
    have hrew : (fun θ φ => Y00 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y00 θ φ)) =
        fun θ φ => (1 / (4 * (Real.pi : ℂ))) * (Y10 θ φ * star (Y10 θ φ)) := by
      ext θ φ
      have h00 : Y00 θ φ * star (Y00 θ φ) = 1 / (4 * (Real.pi : ℂ)) := by
        unfold Y00
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm,
            one_mul, Real.mul_self_sqrt (by positivity)]
        push_cast; ring
      calc Y00 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y00 θ φ)
          = (Y00 θ φ * star (Y00 θ φ)) * (Y10 θ φ * star (Y10 θ φ)) := by ring
        _ = (1 / (4 * (Real.pi : ℂ))) * (Y10 θ φ * star (Y10 θ φ)) := by rw [h00]
    rw [hrew]
    unfold sphereInt at hY10_norm ⊢
    simp_rw [intervalIntegral.integral_const_mul, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hY10_norm, mul_one]
  have hQ1m1 : sphereInt (fun θ φ => Y1m1 θ φ * Y1m1 θ φ * star (Y1m1 θ φ) * star (Y1m1 θ φ)) =
      3 / (10 * (Real.pi : ℂ)) := by
    have hrew : (fun θ φ => Y1m1 θ φ * Y1m1 θ φ * star (Y1m1 θ φ) * star (Y1m1 θ φ)) =
        fun θ φ => (3 / (10 * (Real.pi : ℂ))) * (Y2m2 θ φ * star (Y2m2 θ φ)) := by
      ext θ φ
      have h1 := (hpart1 θ φ).2.2.2.2.1
      have hsq : ((Real.sqrt (3 / (10 * Real.pi)) : ℝ) : ℂ) ^ 2 = 3 / (10 * (Real.pi : ℂ)) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
        push_cast; ring
      calc Y1m1 θ φ * Y1m1 θ φ * star (Y1m1 θ φ) * star (Y1m1 θ φ)
          = (Y1m1 θ φ * Y1m1 θ φ) * star (Y1m1 θ φ * Y1m1 θ φ) := by rw [star_mul']; ring
        _ = ((Real.sqrt (3 / (10 * Real.pi)) : ℝ) : ℂ) ^ 2 * (Y2m2 θ φ * star (Y2m2 θ φ)) := by
            rw [h1, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
        _ = (3 / (10 * (Real.pi : ℂ))) * (Y2m2 θ φ * star (Y2m2 θ φ)) := by rw [hsq]
    rw [hrew]
    unfold sphereInt at hY2m2_norm ⊢
    simp_rw [intervalIntegral.integral_const_mul, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hY2m2_norm, mul_one]
  -- Helper for linear combinations of Y00 and Y20 under sphereInt
  have hY00_Y20_lin : ∀ a b c d : ℝ,
      sphereInt (fun θ φ =>
        ((a : ℂ) * Y00 θ φ + (b : ℂ) * Y20 θ φ) *
        star ((c : ℂ) * Y00 θ φ + (d : ℂ) * Y20 θ φ)) =
        (a : ℂ) * (c : ℂ) + (b : ℂ) * (d : ℂ) := by
    intro a b c d
    have hrew : (fun θ φ => ((a : ℂ) * Y00 θ φ + (b : ℂ) * Y20 θ φ) *
        star ((c : ℂ) * Y00 θ φ + (d : ℂ) * Y20 θ φ)) =
        fun θ φ =>
          ((a * c : ℝ) : ℂ) * (Y00 θ φ * star (Y00 θ φ)) +
          ((a * d : ℝ) : ℂ) * (Y00 θ φ * star (Y20 θ φ)) +
          ((b * c : ℝ) : ℂ) * (Y20 θ φ * star (Y00 θ φ)) +
          ((b * d : ℝ) : ℂ) * (Y20 θ φ * star (Y20 θ φ)) := by
      ext θ φ
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hcont_Y00 : Continuous (fun θ : ℝ => Y00 θ 0) := by unfold Y00; exact continuous_const
    have hcont_Y20 : Continuous (fun θ : ℝ => Y20 θ 0) := by
      unfold Y20
      exact Complex.continuous_ofReal.comp (continuous_const.mul
        ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const))
    have h_indep : ∀ (f g : ℝ → ℝ → ℂ), (∀ θ φ, f θ φ = f θ 0) → (∀ θ φ, g θ φ = g θ 0) →
        Continuous (fun θ => f θ 0) → Continuous (fun θ => g θ 0) →
        sphereInt (fun θ φ => f θ φ + g θ φ) = sphereInt f + sphereInt g := by
      intro f g hf hg hcf hcg
      unfold sphereInt
      have hphi : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ + g θ φ) =
          (∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ) + (∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ) := by
        intro θ
        rw [show (fun φ => f θ φ + g θ φ) = fun _ => f θ 0 + g θ 0 from by ext φ; rw [hf, hg],
            show (fun φ => f θ φ) = fun _ => f θ 0 from by ext φ; rw [hf],
            show (fun φ => g θ φ) = fun _ => g θ 0 from by ext φ; rw [hg]]
        simp
      simp_rw [hphi, add_mul]
      have hi1 : IntervalIntegrable
          (fun θ : ℝ => (∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ) * (Real.sin θ : ℂ))
          MeasureTheory.volume 0 Real.pi := by
        have : (fun θ : ℝ => (∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ) * (Real.sin θ : ℂ)) =
            fun θ => ((2 * Real.pi : ℝ) : ℂ) * f θ 0 * (Real.sin θ : ℂ) := by
          ext θ; rw [show (fun φ => f θ φ) = fun _ => f θ 0 from by ext φ; rw [hf]]
          simp [Complex.real_smul]
        rw [this]
        exact ((continuous_const.mul hcf).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun θ : ℝ => (∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ) * (Real.sin θ : ℂ))
          MeasureTheory.volume 0 Real.pi := by
        have : (fun θ : ℝ => (∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ) * (Real.sin θ : ℂ)) =
            fun θ => ((2 * Real.pi : ℝ) : ℂ) * g θ 0 * (Real.sin θ : ℂ) := by
          ext θ; rw [show (fun φ => g θ φ) = fun _ => g θ 0 from by ext φ; rw [hg]]
          simp [Complex.real_smul]
        rw [this]
        exact ((continuous_const.mul hcg).mul (Complex.continuous_ofReal.comp Real.continuous_sin)).intervalIntegrable _ _
      exact intervalIntegral.integral_add hi1 hi2
    have hsmul : ∀ (k : ℂ) (f : ℝ → ℝ → ℂ), sphereInt (fun θ φ => k * f θ φ) = k * sphereInt f := by
      intro k f; unfold sphereInt
      simp_rw [intervalIntegral.integral_const_mul, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hrew]
    rw [h_indep _ _ (fun _ _ => rfl) (fun _ _ => rfl)
        ((((continuous_const.mul (hcont_Y00.mul hcont_Y00.star)).add
           (continuous_const.mul (hcont_Y00.mul hcont_Y20.star))).add
           (continuous_const.mul (hcont_Y20.mul hcont_Y00.star))))
        (continuous_const.mul (hcont_Y20.mul hcont_Y20.star))]
    rw [h_indep _ _ (fun _ _ => rfl) (fun _ _ => rfl)
        (((continuous_const.mul (hcont_Y00.mul hcont_Y00.star)).add
          (continuous_const.mul (hcont_Y00.mul hcont_Y20.star))))
        (continuous_const.mul (hcont_Y20.mul hcont_Y00.star))]
    rw [h_indep _ _ (fun _ _ => rfl) (fun _ _ => rfl)
        (continuous_const.mul (hcont_Y00.mul hcont_Y00.star))
        (continuous_const.mul (hcont_Y00.mul hcont_Y20.star))]
    rw [hsmul, hsmul, hsmul, hsmul, hY00_norm, hY00_Y20_orth, hY20_Y00_orth, hY20_norm]
    push_cast; ring
  have hQ10 : sphereInt (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y10 θ φ)) =
      9 / (20 * (Real.pi : ℂ)) := by
    have hrew : (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y10 θ φ)) =
        fun θ φ =>
          (((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ +
           ((1 / Real.sqrt (5 * Real.pi) : ℝ) : ℂ) * Y20 θ φ) *
          star (((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ +
                ((1 / Real.sqrt (5 * Real.pi) : ℝ) : ℂ) * Y20 θ φ) := by
      ext θ φ
      have h1 := (hpart1 θ φ).2.2.2.2.2.2.1
      calc Y10 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y10 θ φ)
          = (Y10 θ φ * Y10 θ φ) * star (Y10 θ φ * Y10 θ φ) := by rw [star_mul']; ring
        _ = _ := by rw [h1]
    rw [hrew, hY00_Y20_lin]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hreal : (1 / (2 * Real.sqrt Real.pi)) * (1 / (2 * Real.sqrt Real.pi)) +
        (1 / Real.sqrt (5 * Real.pi)) * (1 / Real.sqrt (5 * Real.pi)) = 9 / (20 * Real.pi) := by
      have h1 : (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) = 4 * Real.pi := by
        nlinarith [Real.sq_sqrt hpi.le]
      have h2 : Real.sqrt (5 * Real.pi) * Real.sqrt (5 * Real.pi) = 5 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      rw [div_mul_div_comm, one_mul, h1, div_mul_div_comm, one_mul, h2]
      field_simp [hpi.ne']; ring
    rw [hreal]; push_cast; ring
  have hQ10_1p1_1m1 : sphereInt (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y1p1 θ φ) * star (Y1m1 θ φ)) =
      -(3 / (20 * (Real.pi : ℂ))) := by
    have hrew : (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y1p1 θ φ) * star (Y1m1 θ φ)) =
        fun θ φ =>
          (((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ +
           ((1 / Real.sqrt (5 * Real.pi) : ℝ) : ℂ) * Y20 θ φ) *
          star (((-(1 / (2 * Real.sqrt Real.pi)) : ℝ) : ℂ) * Y00 θ φ +
                ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) * Y20 θ φ) := by
      ext θ φ
      have h1 := (hpart1 θ φ).2.2.2.2.2.2.1
      have h2 := (hpart1 θ φ).2.2.2.2.2.2.2.2
      calc Y10 θ φ * Y10 θ φ * star (Y1p1 θ φ) * star (Y1m1 θ φ)
          = (Y10 θ φ * Y10 θ φ) * star (Y1p1 θ φ * Y1m1 θ φ) := by rw [star_mul']; ring
        _ = _ := by rw [h1, h2]
    rw [hrew, hY00_Y20_lin]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hreal : (1 / (2 * Real.sqrt Real.pi)) * (-(1 / (2 * Real.sqrt Real.pi))) +
        (1 / Real.sqrt (5 * Real.pi)) * (1 / (2 * Real.sqrt (5 * Real.pi))) = -(3 / (20 * Real.pi)) := by
      have h1 : (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) = 4 * Real.pi := by
        nlinarith [Real.sq_sqrt hpi.le]
      have h2 : Real.sqrt (5 * Real.pi) * (2 * Real.sqrt (5 * Real.pi)) = 10 * Real.pi := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5 * Real.pi)]
      rw [mul_neg, div_mul_div_comm, one_mul, h1, div_mul_div_comm, one_mul, h2]
      field_simp [hpi.ne']; ring
    rw [hreal]; push_cast; ring
  refine ⟨hpart1, ⟨hY00_norm, hY10_norm, hY1m1_norm, hY20_norm, hY2m1_norm, hY2m2_norm,
    hY10_1p1_00_zero, hQ00, hQ01, hQ1m1, hQ10, hQ10_1p1_1m1⟩, ?_, ?_, ?_⟩
  · -- Part 3: Derivation of all 5 normal-form coefficients & standing-wave consistency
    intro ω₀ ω₁ κ G₀p G₁p f₂ f₃ Q₀_0 Q₀_2i0 Q₀_2i1 Q₂_0 Q₂_2i1 Q₁_p Q₁_m Q₁_m2
    dsimp only
    rw [hQ00, hQ01, hQ1m1, hQ10_1p1_1m1, hQ10]
    unfold nfG21 nfGamma0 nfGamma1 nfG31 nfG32Exact nfStandingWaveCoeff
    refine ⟨by field_simp [hpiC]; ring, by field_simp [hpiC], by field_simp [hpiC],
      by field_simp [hpiC]; ring, by field_simp [hpiC]; ring, by field_simp [hpiC]; ring,
      by field_simp [hpiC]; ring⟩
  · -- Part 4: Verbatim Eq. (C.14b) erratum audit
    intro ω₁ κ G₁p f₂ f₃ Q₀_0 Q₀_2i1 Q₂_0 Q₂_2i1
    have hdiff : nfG32Printed ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 -
        nfG32Exact ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 =
        nfPrefactor ω₁ κ G₁p / (8 * (Real.pi : ℂ)) * f₂ ^ 2 * (Q₀_0 - Q₀_2i1) := by
      unfold nfG32Printed nfG32Exact
      field_simp [hpiC]; ring
    refine ⟨hdiff, ?_⟩
    intro hP
    have hP8 : nfPrefactor ω₁ κ G₁p / (8 * (Real.pi : ℂ)) ≠ 0 :=
      div_ne_zero hP (mul_ne_zero (by norm_num) hpiC)
    refine ⟨?_, ?_⟩
    · constructor
      · intro heq
        have h0 : nfPrefactor ω₁ κ G₁p / (8 * (Real.pi : ℂ)) * f₂ ^ 2 * (Q₀_0 - Q₀_2i1) = 0 := by
          rw [← hdiff, heq, sub_self]
        rcases mul_eq_zero.mp h0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with hbad | hf2
          · exact absurd hbad hP8
          · exact Or.inl (eq_zero_of_pow_eq_zero hf2)
        · exact Or.inr (sub_eq_zero.mp h2)
      · rintro (rfl | rfl)
        · exact sub_eq_zero.mp (by rw [hdiff]; ring)
        · exact sub_eq_zero.mp (by rw [hdiff]; ring)
    · intro hf₂ hQ heq
      have hSW : nfG31 ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 +
          nfG32Exact ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 =
          nfStandingWaveCoeff ω₁ κ G₁p f₂ f₃ Q₀_0 Q₀_2i1 Q₂_0 Q₂_2i1 := by
        unfold nfG31 nfG32Exact nfStandingWaveCoeff; field_simp [hpiC]; ring
      have hsub : nfG32Printed ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 -
          nfG32Exact ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 = 0 := by
        linear_combination heq - hSW
      rw [hdiff] at hsub
      exact (mul_ne_zero (mul_ne_zero hP8 (pow_ne_zero 2 hf₂)) (sub_ne_zero.mpr hQ)) hsub
  · -- Part 5: Explicit balanced-kernel sign-flip witness & Wigner-3j index audit
    refine ⟨?_, ?_, by omega, by omega⟩
    · unfold nfG32Exact nfPrefactor
      have hval : ((1 + Complex.I * 0) / (1 * (1 - 1 * 0)) / (40 * (Real.pi : ℂ)) *
          (3 * (1 / 3 : ℂ) + 1 ^ 2 * (5 * (-1) + 6 * 0 - 2 * 0))) =
          ((-(1 / (10 * Real.pi)) : ℝ) : ℂ) := by
        push_cast; field_simp [hpiC]; ring
      rw [hval, Complex.ofReal_re]
      have : 0 < 1 / (10 * Real.pi) := by positivity
      linarith
    · unfold nfG32Printed nfPrefactor
      have hval : ((1 + Complex.I * 0) / (1 * (1 - 1 * 0)) / (40 * (Real.pi : ℂ)) *
          (3 * (1 / 3 : ℂ) + 1 ^ 2 * (5 * 0 + 6 * 0 - 2 * 0))) =
          (((1 / (40 * Real.pi)) : ℝ) : ℂ) := by
        push_cast; field_simp [hpiC]; ring
      rw [hval, Complex.ofReal_re]
      positivity

/-! ## Theorem 5: Double-Hopf reduction `(39) -> (42)`, 6-equilibrium stability & Gaunt no-go -/

theorem solution_double_hopf_reduction_equilibria_stability_and_quasi_periodic_nogo :
    StatementDoubleHopfReductionEquilibriaStabilityAndQuasiPeriodicNoGo := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Cauchy-Schwarz cone 0 <= x_2 <= x_3
    intro zm1 z0 zp1
    refine ⟨norm_nonneg _, ?_, ?_, ?_⟩
    · unfold quadInvQ modeNormSq
      calc ‖z0 ^ 2 - 2 * zm1 * zp1‖
          ≤ ‖z0 ^ 2‖ + ‖2 * zm1 * zp1‖ := norm_sub_le _ _
        _ = ‖z0‖ ^ 2 + 2 * ‖zm1‖ * ‖zp1‖ := by
            rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat]
        _ ≤ ‖zm1‖ ^ 2 + ‖z0‖ ^ 2 + ‖zp1‖ ^ 2 := by
            nlinarith [sq_nonneg (‖zm1‖ - ‖zp1‖)]
        _ = Complex.normSq zm1 + Complex.normSq z0 + Complex.normSq zp1 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    · unfold quadInvQ; simp
    · unfold quadInvQ modeNormSq
      simp [Complex.sq_norm]
  · -- Part 2: Exact ODE reduction (39) -> (42) via clean complex algebra
    intro ρ₀ ρ₁ ω₀ ω₁ a₁ a₂ b₁ b₂ b₃ w zm1 z0 zp1
    dsimp only
    have hstar : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
      apply Complex.ext
      · simp [Complex.mul_re, Complex.normSq_apply]
      · simp [Complex.mul_im]; ring
    have hmul_star : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
      apply Complex.ext
      · simp [Complex.mul_re, Complex.normSq_apply]
      · simp [Complex.mul_im]; ring
    have hre_mul_real : ∀ (c : ℂ) (r : ℝ), (c * (r : ℂ)).re = c.re * r := fun c r => by
      simp [Complex.mul_re]
    have hdQ : 2 * z0 * dhZ0Dot ρ₁ ω₁ b₁ b₂ b₃ w zm1 z0 zp1 -
        2 * dhZm1Dot ρ₁ ω₁ b₁ b₂ b₃ w zm1 z0 zp1 * zp1 -
        2 * zm1 * dhZp1Dot ρ₁ ω₁ b₁ b₂ b₃ w zm1 z0 zp1 =
        2 * (((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) +
          (b₁ + b₂) * (modeNormSq zm1 z0 zp1 : ℂ) + b₃ * (Complex.normSq w : ℂ)) *
          quadInvQ zm1 z0 zp1 := by
      unfold dhZ0Dot dhZm1Dot dhZp1Dot quadInvQ modeNormSq
      push_cast
      rw [← hmul_star zm1, ← hmul_star z0, ← hmul_star zp1]
      ring
    refine ⟨?_, hdQ, ?_, ?_⟩
    · unfold dhWDot redX1Dot
      have hfac : star w * (((ρ₀ : ℂ) + Complex.I * (ω₀ : ℂ)) * w +
          a₁ * w * (Complex.normSq w : ℂ) + a₂ * w * (modeNormSq zm1 z0 zp1 : ℂ)) =
          (((ρ₀ : ℂ) + Complex.I * (ω₀ : ℂ)) + a₁ * (Complex.normSq w : ℂ) +
            a₂ * (modeNormSq zm1 z0 zp1 : ℂ)) * (Complex.normSq w : ℂ) := by
        rw [← hstar w]; ring
      rw [hfac, hre_mul_real]
      simp [Complex.add_re, Complex.mul_re]
      ring
    · rw [hdQ]
      set Q := quadInvQ zm1 z0 zp1
      set C := ((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) +
          (b₁ + b₂) * (modeNormSq zm1 z0 zp1 : ℂ) + b₃ * (Complex.normSq w : ℂ)
      have hfac : star Q * (2 * C * Q) = (2 * C) * (Complex.normSq Q : ℂ) := by
        rw [← hstar Q]; ring
      rw [hfac, hre_mul_real, ← Complex.sq_norm]
      unfold redX2Dot
      have hCre : (2 * C).re = 2 * (ρ₁ + (b₁.re + b₂.re) * modeNormSq zm1 z0 zp1 + b₃.re * Complex.normSq w) := by
        dsimp [C]; simp [Complex.add_re, Complex.mul_re]
      rw [hCre]; ring
    · unfold dhZm1Dot dhZ0Dot dhZp1Dot redX3Dot
      set Q := quadInvQ zm1 z0 zp1
      have hstarQ : star Q = star z0 ^ 2 - 2 * star zm1 * star zp1 := by
        dsimp [Q]; unfold quadInvQ
        simp [map_ofNat]
      have hfac : star zm1 * (((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * zm1 +
            b₁ * zm1 * (modeNormSq zm1 z0 zp1 : ℂ) + b₂ * (-star zp1) * Q +
            b₃ * zm1 * (Complex.normSq w : ℂ)) +
          star z0 * (((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * z0 +
            b₁ * z0 * (modeNormSq zm1 z0 zp1 : ℂ) + b₂ * star z0 * Q +
            b₃ * z0 * (Complex.normSq w : ℂ)) +
          star zp1 * (((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * zp1 +
            b₁ * zp1 * (modeNormSq zm1 z0 zp1 : ℂ) + b₂ * (-star zm1) * Q +
            b₃ * zp1 * (Complex.normSq w : ℂ)) =
          (((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) + b₁ * (modeNormSq zm1 z0 zp1 : ℂ) +
            b₃ * (Complex.normSq w : ℂ)) * (modeNormSq zm1 z0 zp1 : ℂ) +
          b₂ * (Complex.normSq Q : ℂ) := by
        have hQprod : b₂ * (star z0 ^ 2 - 2 * star zm1 * star zp1) * Q =
            b₂ * (Complex.normSq Q : ℂ) := by
          rw [← hstarQ, mul_assoc, hstar Q]
        rw [← hQprod]
        unfold modeNormSq
        push_cast
        rw [← hstar zm1, ← hstar z0, ← hstar zp1]
        ring
      rw [hfac, Complex.add_re, hre_mul_real, hre_mul_real, Complex.sq_norm]
      simp [Complex.add_re, Complex.mul_re]
      ring
  · -- Part 3: Boundary factorization and x_2 = x_3 equilibrium forcing
    intro ρ₁ b₁t b₂t b₃t x₁ x₂ x₃
    refine ⟨by unfold redX2Dot redX3Dot; ring, ?_⟩
    intro hx₂ hx₃ hb₂ h2 h3
    unfold redX2Dot at h2
    unfold redX3Dot at h3
    have hfac : ρ₁ + (b₁t + b₂t) * x₃ + b₃t * x₁ = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by positivity)
    have hsq : 2 * b₂t * (x₂ ^ 2 - x₃ ^ 2) = 0 := by
      linear_combination h3 - 2 * x₃ * hfac
    have hdiff : x₂ ^ 2 - x₃ ^ 2 = 0 :=
      (mul_eq_zero.mp hsq).resolve_left (mul_ne_zero (by norm_num) hb₂)
    have hprod : (x₂ - x₃) * (x₂ + x₃) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hsub | hadd
    · linarith
    · linarith
  · -- Part 4: Complete classification & Jacobian eigenvalues of all equilibria (ii)-(vi)
    intro ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t hρ₀ hρ₁ ha₁ hb₁ hb12
    have ha₁_ne : a₁t ≠ 0 := ne_of_lt ha₁
    have hb₁_ne : b₁t ≠ 0 := ne_of_lt hb₁
    have hb12_ne : b₁t + b₂t ≠ 0 := ne_of_lt hb12
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- (ii) Bulk oscillation
      dsimp only
      unfold redX1Dot redX2Dot redX3Dot redJacobian
      refine ⟨by field_simp [ha₁_ne]; ring, by ring, by ring,
        by simp; field_simp [ha₁_ne]; ring,
        by simp, by simp⟩
    · -- (iii) Travelling wave
      dsimp only
      unfold redX1Dot redX2Dot redX3Dot redJacobian
      refine ⟨by ring, by ring, by field_simp [hb₁_ne]; ring,
        by simp,
        by simp; field_simp [hb₁_ne]; ring,
        by simp; field_simp [hb₁_ne]; ring,
        ?_⟩
      constructor
      · intro hlt
        have hpos : 0 < -2 * ρ₁ / b₁t := div_pos_of_neg_of_neg (by linarith) hb₁
        have hrew : -2 * ρ₁ * b₂t / b₁t = (-2 * ρ₁ / b₁t) * b₂t := by ring
        rw [hrew] at hlt
        nlinarith
      · intro hb2
        have hpos : 0 < -2 * ρ₁ / b₁t := div_pos_of_neg_of_neg (by linarith) hb₁
        have hrew : -2 * ρ₁ * b₂t / b₁t = (-2 * ρ₁ / b₁t) * b₂t := by ring
        rw [hrew]
        nlinarith
    · -- (v) Standing wave
      dsimp only
      refine ⟨by unfold redX1Dot; ring,
        by unfold redX2Dot; field_simp [hb12_ne]; ring,
        by unfold redX3Dot; field_simp [hb12_ne]; ring,
        ?_, ?_, ?_, ?_, ?_⟩
      · ext i; fin_cases i <;>
        · simp [redJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · ext i; fin_cases i <;>
        · simp [redJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          try (field_simp [hb12_ne]; ring)
      · ext i; fin_cases i <;>
        · simp [redJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          try (field_simp [hb12_ne]; ring)
      · intro lam
        rw [Matrix.det_fin_three]
        simp [redJacobian]
        field_simp [hb12_ne]
        ring
      · constructor
        · intro hlt
          have hneg : 4 * ρ₁ / (b₁t + b₂t) < 0 := div_neg_of_pos_of_neg (by linarith) hb12
          have hrew : 4 * ρ₁ * b₂t / (b₁t + b₂t) = (4 * ρ₁ / (b₁t + b₂t)) * b₂t := by ring
          rw [hrew] at hlt
          nlinarith
        · intro hb2
          have hneg : 4 * ρ₁ / (b₁t + b₂t) < 0 := div_neg_of_pos_of_neg (by linarith) hb12
          have hrew : 4 * ρ₁ * b₂t / (b₁t + b₂t) = (4 * ρ₁ / (b₁t + b₂t)) * b₂t := by ring
          rw [hrew]
          nlinarith
    · -- (iv) Quasi-periodic bulk + travelling wave
      intro x₁q x₃q _ _ h1 h2
      dsimp only
      have hr0 : ρ₀ = -(a₁t * x₁q + a₂t * x₃q) := by linarith
      have hr1 : ρ₁ = -(b₃t * x₁q + b₁t * x₃q) := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [redJacobian]; rw [hr0, hr1]; ring
      · unfold deltaTW; simp [redJacobian]; rw [hr0, hr1]; ring
      · simp [redJacobian]; rw [hr1]; ring
      · intro lam
        rw [Matrix.det_fin_three]
        unfold deltaTW
        simp [redJacobian]
        rw [hr0, hr1]; ring
    · -- (vi) Quasi-periodic bulk + standing wave
      intro x₁m x₃m _ _ h1 h2
      dsimp only
      have hr0 : ρ₀ = -(a₁t * x₁m + a₂t * x₃m) := by linarith
      have hr1 : ρ₁ = -(b₃t * x₁m + (b₁t + b₂t) * x₃m) := by linarith
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i <;>
        · simp [redJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          try (rw [hr1]; ring)
      · intro lam
        rw [Matrix.det_fin_three]
        unfold deltaSW
        simp [redJacobian]
        rw [hr0, hr1]; ring
  · -- Part 5: Universal Gaunt no-go theorem at f''(uhat) = 0
    intro ω₀ ω₁ κ G₀p G₁p f₃ Q₀_0 Q₀_2i0 Q₀_2i1 Q₂_0 Q₂_2i1 Q₁_p Q₁_m Q₁_m2
    dsimp only
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have ha2 : nfGamma0 ω₀ κ G₀p 0 f₃ Q₀_0 Q₁_p Q₁_m =
        2 * nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0 := by
      unfold nfGamma0 nfG21; field_simp [hpiC]; ring
    have hb2 : nfG32Exact ω₁ κ G₁p 0 f₃ Q₀_2i1 Q₂_0 Q₂_2i1 =
        (1 / 2 : ℂ) * nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1 := by
      unfold nfG32Exact nfG31; field_simp [hpiC]; ring
    have hb3 : nfGamma1 ω₁ κ G₁p 0 f₃ Q₀_0 Q₁_p Q₁_m2 =
        (5 / 3 : ℂ) * nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1 := by
      unfold nfGamma1 nfG31; field_simp [hpiC]; ring
    refine ⟨ha2, hb2, hb3, ?_⟩
    intro ha1r hb1r
    have ha2r : (nfGamma0 ω₀ κ G₀p 0 f₃ Q₀_0 Q₁_p Q₁_m).re =
        2 * (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re := by
      rw [ha2]; simp
    have hb2r : (nfG32Exact ω₁ κ G₁p 0 f₃ Q₀_2i1 Q₂_0 Q₂_2i1).re =
        (1 / 2 : ℝ) * (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re := by
      rw [hb2]; simp [Complex.mul_re]
    have hb3r : (nfGamma1 ω₁ κ G₁p 0 f₃ Q₀_0 Q₁_p Q₁_m2).re =
        (5 / 3 : ℝ) * (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re := by
      rw [hb3]; simp [Complex.mul_re]
    have hdTW : deltaTW (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re
        (nfGamma0 ω₀ κ G₀p 0 f₃ Q₀_0 Q₁_p Q₁_m).re
        (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re
        (nfGamma1 ω₁ κ G₁p 0 f₃ Q₀_0 Q₁_p Q₁_m2).re =
        -(7 / 3 : ℝ) * (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re *
          (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re := by
      unfold deltaTW; rw [ha2r, hb3r]; ring
    have hdSW : deltaSW (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re
        (nfGamma0 ω₀ κ G₀p 0 f₃ Q₀_0 Q₁_p Q₁_m).re
        (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re
        (nfG32Exact ω₁ κ G₁p 0 f₃ Q₀_2i1 Q₂_0 Q₂_2i1).re
        (nfGamma1 ω₁ κ G₁p 0 f₃ Q₀_0 Q₁_p Q₁_m2).re =
        -(11 / 6 : ℝ) * (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re *
          (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re := by
      unfold deltaSW; rw [ha2r, hb2r, hb3r]; ring
    have hprod_pos : 0 < (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re *
        (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re := mul_pos_of_neg_of_neg ha1r hb1r
    refine ⟨by linarith, hdTW, by nlinarith, hdSW, by nlinarith, ?_⟩
    intro ρ₀ ρ₁ hρ₀ hρ₁ hlow hhigh
    rw [ha2r, hb2r, hb3r]
    have ha1_ne : (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re ≠ 0 := ne_of_lt ha1r
    have hb1_ne : (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re ≠ 0 := ne_of_lt hb1r
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (5 / 3 : ℝ) * (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re *
          (-ρ₀ / (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re) =
          -((5 / 3 : ℝ) * ((nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re /
            (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re) * ρ₀) := by
        field_simp [ha1_ne]
      rw [h1]; linarith
    · have h2 : 2 * (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re *
          (-ρ₁ / (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re) =
          -(2 * ((nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re /
            (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re) * ρ₁) := by
        field_simp [hb1_ne]
      rw [h2]
      have hmul : ρ₀ < 2 * ((nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re /
          (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re) * ρ₁ := by
        have hpos : 0 < 2 * ((nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re /
            (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re) := by
          have := div_pos_of_neg_of_neg ha1r hb1r
          linarith
        have hstep := mul_lt_mul_of_pos_left hlow hpos
        have hsimp : 2 * ((nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re /
            (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re) *
            ((1 / 2 : ℝ) * ((nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re /
              (nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0).re) * ρ₀) = ρ₀ := by
          field_simp [ha1_ne, hb1_ne]
        linarith
      linarith
    · have h3 : -2 * ρ₁ * ((1 / 2 : ℝ) * (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re) /
          (nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1).re = -ρ₁ := by
        field_simp [hb1_ne]
      rw [h3]; linarith

end BioProblems.SphericalBrainNunezWaves
