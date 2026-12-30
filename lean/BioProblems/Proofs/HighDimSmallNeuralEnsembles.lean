import BioProblems.Statements.HighDimSmallNeuralEnsembles

/-!
# Proofs for The Unreasonable Effectiveness of Small Neural Ensembles in High-Dimensional Brain

Complete machine-checked Lean 4 proofs for A. N. Gorban, V. A. Makarov, and I. Y. Tyukin (2019),
*Physics of Life Reviews* 29:55–88 (DOI: 10.1016/j.plrev.2018.09.005), arXiv:1809.07656.
-/

namespace BioProblems.HighDimSmallNeuralEnsembles

/-! ### Private auxiliary lemmas -/

private lemma fisherSeparable_iff_not_mem_excludedBall {n : ℕ} {α : ℝ} (hα : 0 < α)
    (x y : EuclideanSpace ℝ (Fin n)) :
    fisherSeparable α x y ↔ x ∉ excludedBall α y := by
  unfold fisherSeparable excludedBall
  simp only [Set.mem_ofPred_eq, not_lt]
  have h2α : 0 < 2 * α := by linarith
  have hsq : ‖x - (1 / (2 * α)) • y‖ ^ 2 - (‖y‖ / (2 * α)) ^ 2 =
      (α * inner ℝ x x - inner ℝ x y) / α := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hα.ne', h2α.ne']
    ring
  constructor
  · intro h
    have hdiff : 0 ≤ (α * inner ℝ x x - inner ℝ x y) / α :=
      div_nonneg (by linarith) hα.le
    have hle : (‖y‖ / (2 * α)) ^ 2 ≤ ‖x - (1 / (2 * α)) • y‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hle
  · intro h
    have hle : (‖y‖ / (2 * α)) ^ 2 ≤ ‖x - (1 / (2 * α)) • y‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h
    have hdiff : 0 ≤ (α * inner ℝ x x - inner ℝ x y) / α := by linarith
    have hmul : 0 ≤ α * inner ℝ x x - inner ℝ x y := by
      have := mul_nonneg hdiff hα.le
      rwa [div_mul_cancel₀ _ hα.ne'] at this
    linarith

private lemma neuronRejects_iff_fisher {n : ℕ} (α : ℝ) (c w x : EuclideanSpace ℝ (Fin n)) :
    neuronRejects α c w x ↔ fisherSeparable α w (x - c) := by
  unfold neuronRejects neuronThreshold fisherSeparable
  rw [inner_sub_right]
  constructor <;> intro h <;> linarith

private lemma neuronDetects_iff_not_fisher {n : ℕ} (α : ℝ) (c w x : EuclideanSpace ℝ (Fin n)) :
    neuronDetects α c w x ↔ ¬ fisherSeparable α w (x - c) := by
  unfold neuronDetects neuronThreshold fisherSeparable
  rw [inner_sub_right, not_le]
  constructor <;> intro h <;> linarith

/-- Elementary strict inequality `(1 - x) * exp x < (1 + x) * exp (-x)` for `x > 0`. -/
private lemma one_sub_mul_exp_lt_one_add_mul_exp_neg {x : ℝ} (hx : 0 < x) :
    (1 - x) * Real.exp x < (1 + x) * Real.exp (-x) := by
  let h : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt h (t * (Real.exp t - Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Pi.neg_apply, mul_neg_one] using (hasDerivAt_id' t).neg.exp
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      rwa [show (0 : ℝ) - 1 = -1 by ring] at this
    have h4 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hmul := (h1.mul h2).sub (h3.mul h4)
    rwa [show (1 * Real.exp (-t) + (1 + t) * -Real.exp (-t)) -
        (-1 * Real.exp t + (1 - t) * Real.exp t) = t * (Real.exp t - Real.exp (-t)) by ring] at hmul
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hderiv t).deriv]
      have hexp : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
      exact mul_pos ht0 (by linarith)
  have h0 : h 0 = 0 := by simp [h]
  have hpos : h 0 < h x := hmono (Set.mem_Ici.mpr le_rfl) (le_of_lt hx) hx
  rw [h0] at hpos
  dsimp only [h] at hpos
  linarith

/-- Robbins-Stirling ratio `Q(n) = Γ(n/2 + 1) / (√(π n) * (n / (2e))^(n/2))`. -/
private noncomputable def gammaStirlingRatio (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + 1) /
    (Real.sqrt (Real.pi * (n : ℝ)) * ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2))

private lemma gammaStirlingRatio_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gammaStirlingRatio n := by
  unfold gammaStirlingRatio
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsq : 0 < Real.sqrt (Real.pi * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hrp : 0 < ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact div_pos hG (mul_pos hsq hrp)

private lemma gammaStirlingRatio_step_lt {n : ℕ} (hn : 1 ≤ n) :
    gammaStirlingRatio (n + 2) < gammaStirlingRatio n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- Step 1: exact algebraic simplification of Q(n+2) / Q(n) = e * (n / (n+2))^((n+1)/2)
  have hGstep : Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) =
      ((n : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) := by
    have harg : ((n + 2 : ℕ) : ℝ) / 2 + 1 = ((n : ℝ) / 2 + 1) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one (by linarith)]
  have hpow_step : (((n + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ ((((n + 2 : ℕ) : ℝ)) / 2) =
      (((n : ℝ) + 2) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) * (((n : ℝ) + 2) / (2 * Real.exp 1)) := by
    have hbase : ((n + 2 : ℕ) : ℝ) / (2 * Real.exp 1) = ((n : ℝ) + 2) / (2 * Real.exp 1) := by
      push_cast; ring
    have hexp_eq : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
    rw [hbase, hexp_eq, Real.rpow_add (by positivity), Real.rpow_one]
  have hratio : gammaStirlingRatio (n + 2) / gammaStirlingRatio n =
      Real.exp 1 * ((n : ℝ) / ((n : ℝ) + 2)) ^ (((n : ℝ) + 1) / 2) := by
    unfold gammaStirlingRatio
    rw [hGstep, hpow_step]
    have hGne : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hsqn : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul hpi.le _
    have hsqn2 : Real.sqrt (Real.pi * ((n + 2 : ℕ) : ℝ)) =
        Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2) := by
      push_cast; exact Real.sqrt_mul hpi.le _
    rw [hsqn, hsqn2]
    have hsqrt_div : Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 2) =
        ((n : ℝ) / ((n : ℝ) + 2)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_div hn_pos.le, Real.sqrt_eq_rpow]
    have hpow_div : ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) /
        (((n : ℝ) + 2) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) =
        ((n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) := by
      rw [← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [he.ne']
    have hpow_comb : ((n : ℝ) / ((n : ℝ) + 2)) ^ ((1 : ℝ) / 2) *
        ((n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) =
        ((n : ℝ) / ((n : ℝ) + 2)) ^ (((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsqn2_ne : Real.sqrt ((n : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr hn2_pos).ne'
    have hrp1_ne : ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hrp2_ne : (((n : ℝ) + 2) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc
      (((n : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
          (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 2) *
            ((((n : ℝ) + 2) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) *
              (((n : ℝ) + 2) / (2 * Real.exp 1))))) /
        (Real.Gamma ((n : ℝ) / 2 + 1) /
          (Real.sqrt Real.pi * Real.sqrt (n : ℝ) *
            ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2)))
        = Real.exp 1 * (Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 2)) *
            (((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) /
              (((n : ℝ) + 2) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2)) := by
          field_simp [hGne, hsqpi_ne, hsqn_ne, hsqn2_ne, hrp1_ne, hrp2_ne, he.ne', hn2_pos.ne']
      _ = Real.exp 1 * (((n : ℝ) / ((n : ℝ) + 2)) ^ ((1 : ℝ) / 2) *
            ((n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2)) := by
          rw [hsqrt_div, hpow_div]; ring
      _ = Real.exp 1 * ((n : ℝ) / ((n : ℝ) + 2)) ^ (((n : ℝ) + 1) / 2) := by
          rw [hpow_comb]
  -- Step 2: show e * (n / (n+2))^((n+1)/2) < 1 using one_sub_mul_exp_lt_one_add_mul_exp_neg
  have hlt1 : Real.exp 1 * ((n : ℝ) / ((n : ℝ) + 2)) ^ (((n : ℝ) + 1) / 2) < 1 := by
    let x : ℝ := 1 / ((n : ℝ) + 1)
    have hx : 0 < x := by positivity
    have hkey := one_sub_mul_exp_lt_one_add_mul_exp_neg hx
    have h1mx : 1 - x = (n : ℝ) / ((n : ℝ) + 1) := by
      dsimp only [x]; field_simp [hn1_pos.ne']; ring
    have h1px : 1 + x = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      dsimp only [x]; field_simp [hn1_pos.ne']; ring
    have hexp2 : Real.exp (2 * x) < ((n : ℝ) + 2) / (n : ℝ) := by
      have hmul : (1 - x) * Real.exp (2 * x) < 1 + x := by
        have := mul_lt_mul_of_pos_right hkey (Real.exp_pos x)
        have hL : (1 - x) * Real.exp x * Real.exp x = (1 - x) * Real.exp (2 * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hR : (1 + x) * Real.exp (-x) * Real.exp x = 1 + x := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rwa [hL, hR] at this
      rw [h1mx, h1px] at hmul
      have hdiv : ((n : ℝ) / ((n : ℝ) + 1)) * Real.exp (2 * x) * (((n : ℝ) + 1) / (n : ℝ)) <
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) :=
        mul_lt_mul_of_pos_right hmul (by positivity)
      have hL2 : ((n : ℝ) / ((n : ℝ) + 1)) * Real.exp (2 * x) * (((n : ℝ) + 1) / (n : ℝ)) =
          Real.exp (2 * x) := by field_simp [hn_pos.ne', hn1_pos.ne']
      have hR2 : (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) =
          ((n : ℝ) + 2) / (n : ℝ) := by field_simp [hn_pos.ne', hn1_pos.ne']
      rwa [hL2, hR2] at hdiv
    have hrpow := Real.rpow_lt_rpow (Real.exp_pos (2 * x)).le hexp2
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)
    have hL3 : (Real.exp (2 * x)) ^ (((n : ℝ) + 1) / 2) = Real.exp 1 := by
      rw [← Real.exp_mul]
      congr 1
      dsimp only [x]
      field_simp [hn1_pos.ne']
    rw [hL3] at hrpow
    have hmul_one : (((n : ℝ) + 2) / (n : ℝ)) ^ (((n : ℝ) + 1) / 2) *
        ((n : ℝ) / ((n : ℝ) + 2)) ^ (((n : ℝ) + 1) / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have h1 : ((n : ℝ) + 2) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) + 2)) = 1 := by
        field_simp [hn_pos.ne', hn2_pos.ne']
      rw [h1, Real.one_rpow]
    have hpos_rpow : 0 < ((n : ℝ) / ((n : ℝ) + 2)) ^ (((n : ℝ) + 1) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    have := mul_lt_mul_of_pos_right hrpow hpos_rpow
    rwa [hmul_one] at this
  have hQpos := gammaStirlingRatio_pos hn
  have hlt := (div_lt_one hQpos).mp (by rwa [hratio])
  exact hlt

/-- Closed form of `Γ(k + 3/2) = ((2k+2)! / (4^(k+1) * (k+1)!)) * √π`. -/
private lemma gamma_half_int_eq (k : ℕ) :
    Real.Gamma ((2 * k + 1 : ℕ) / (2 : ℝ) + 1) =
      (((2 * k + 2).factorial : ℝ) / ((4 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ))) *
        Real.sqrt Real.pi := by
  induction k with
  | zero =>
    have harg : ((2 * 0 + 1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [harg, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    norm_num [Nat.factorial]
  | succ k ih =>
    have harg : ((2 * (k + 1) + 1 : ℕ) : ℝ) / 2 + 1 =
        (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one (by positivity), ih]
    have hf1 : (2 * (k + 1) + 2).factorial =
        (2 * k + 4) * (2 * k + 3) * (2 * k + 2).factorial := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.factorial_succ]
      ring
    have hf2 : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := by
      rw [Nat.factorial_succ]
    rw [hf1, hf2]
    push_cast
    have h4 : (4 : ℝ) ^ (k + 1 + 1) = 4 * (4 : ℝ) ^ (k + 1) := by ring
    rw [h4]
    have hne1 : ((4 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
    have hne2 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
    ring

private lemma gammaStirlingRatio_even_ge_one {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ gammaStirlingRatio (2 * m) := by
  unfold gammaStirlingRatio
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG : Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1) = (m.factorial : ℝ) := by
    have harg : ((2 * m : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_nat_eq_factorial]
  have hden : Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ)) *
      (((2 * m : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((2 * m : ℕ) : ℝ) / 2) =
      Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    have h1 : Real.pi * ((2 * m : ℕ) : ℝ) = 2 * Real.pi * (m : ℝ) := by push_cast; ring
    have h2 : ((2 * m : ℕ) : ℝ) / (2 * Real.exp 1) = (m : ℝ) / Real.exp 1 := by
      push_cast; field_simp [(Real.exp_pos 1).ne']
    have h3 : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    rw [h1, h2, h3, Real.rpow_natCast]
  rw [hG, hden]
  have hst := Stirling.le_factorial_stirling m
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    have h1 : 0 < Real.sqrt (2 * Real.pi * (m : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < ((m : ℝ) / Real.exp 1) ^ m := pow_pos (by positivity) m
    exact mul_pos h1 h2
  exact (one_le_div hden_pos).mpr hst

private lemma gammaStirlingRatio_gt_one {n : ℕ} (hn : 1 ≤ n) :
    1 < gammaStirlingRatio n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · have hm : 1 ≤ m := by omega
    have hstep := gammaStirlingRatio_step_lt (n := 2 * m) (by omega)
    have hge := gammaStirlingRatio_even_ge_one (m := m + 1) (by omega)
    have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [show m + m = 2 * m by omega]
    linarith [h2m ▸ hge]
  · -- Odd n = 2*k + 1: use strict step monotonicity Q(2(j+1)+1) < Q(2j+1) and limit Q(2j+1) → 1
    have hanti : ∀ j : ℕ, gammaStirlingRatio (2 * (j + 1) + 1) < gammaStirlingRatio (2 * j + 1) := by
      intro j
      have := gammaStirlingRatio_step_lt (n := 2 * j + 1) (by omega)
      rwa [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega] at this
    have hmono_le : ∀ a b : ℕ, a ≤ b →
        gammaStirlingRatio (2 * b + 1) ≤ gammaStirlingRatio (2 * a + 1) := by
      intro a b hab
      induction hab with
      | refl => exact le_refl _
      | @step m _ ih => exact le_trans (hanti m).le ih
    -- Show Tendsto (fun j => gammaStirlingRatio (2 * j + 1)) atTop (nhds 1)
    have htend : Filter.Tendsto (fun j : ℕ => gammaStirlingRatio (2 * j + 1))
        Filter.atTop (nhds 1) := by
      -- Express Q(2j+1) in terms of stirlingSeq(2j+2) / stirlingSeq(j+1) and (1 + 1/(2j+1))^(j+1) / √e
      have hrewrite : ∀ j : ℕ, gammaStirlingRatio (2 * j + 1) =
          (Stirling.stirlingSeq (2 * j + 2) / Stirling.stirlingSeq (j + 1)) *
          (((1 + 1 / (2 * (j : ℝ) + 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
            Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1)) / Real.sqrt (Real.exp 1)) := by
        intro j
        unfold gammaStirlingRatio Stirling.stirlingSeq
        rw [gamma_half_int_eq j]
        have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h2j1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
        have h2j2 : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
        have hf1_ne : ((2 * j + 2).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2_ne : ((j + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h4_eq : (4 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (2 * j + 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by omega]
        have hrp_odd : (((2 * j + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((2 * j + 1 : ℕ) : ℝ) / 2) =
            (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) := by
          have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; rfl
          rw [hcast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        have hpow_rat : (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1) =
            (((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 2)) ^ ((1 : ℝ) / 2) := by
          have hbase : (2 * (j : ℝ) + 2) / (2 * Real.exp 1) = ((j : ℝ) + 1) / Real.exp 1 := by
            field_simp [he.ne']
          rw [hbase]
          symm
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have hexp_eq : ((2 * j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((j + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hexp_eq, Real.rpow_natCast]
        have hpow_div :
            (((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) /
            (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) =
            ((1 + 1 / (2 * (j : ℝ) + 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.div_rpow (by positivity) (by positivity), ← div_pow]
          congr 2
          field_simp [he.ne', h2j1.ne']
          ring
        have h2j2_pow : (((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 2)) ^ ((1 : ℝ) / 2) =
            (((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
              Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) := by
          rw [pow_succ, Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow]
        have hsqrt_comb : Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) /
            Real.sqrt (2 * (j : ℝ) + 1) =
            Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1)) / (Real.sqrt 2 * Real.sqrt (Real.exp 1)) := by
          rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by norm_num),
            ← Real.sqrt_div (by positivity)]
          congr 1
          field_simp [he.ne', h2j1.ne']
          ring
        have hsq_2j2 : Real.sqrt (2 * ((2 * j + 2 : ℕ) : ℝ)) / Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) =
            Real.sqrt 2 := by
          rw [← Real.sqrt_div (by positivity)]
          congr 1
          push_cast
          field_simp [hj1.ne']
        have hpow_2j2 : (((2 * j + 2 : ℕ) : ℝ) / Real.exp 1) ^ (2 * j + 2) /
            ((4 : ℝ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1)) =
            (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1) := by
          rw [h4_eq]
          have hnum : (((2 * j + 2 : ℕ) : ℝ) / Real.exp 1) ^ (2 * j + 2) =
              (2 : ℝ) ^ (2 * j + 2) * ((((j : ℝ) + 1) / Real.exp 1) ^ (j + 1)) ^ 2 := by
            rw [← pow_mul, show (j + 1) * 2 = 2 * j + 2 by omega, ← mul_pow]
            congr 1; push_cast; field_simp [he.ne']
          rw [hnum]
          have hcastj : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [hcastj]
          have hne_a : (2 : ℝ) ^ (2 * j + 2) ≠ 0 := by positivity
          have hne_b : (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1) ≠ 0 := by positivity
          field_simp [hne_a, hne_b]
        -- Combine all factors cleanly
        have hsq_pi_n : Real.sqrt (Real.pi * ((2 * j + 1 : ℕ) : ℝ)) =
            Real.sqrt Real.pi * Real.sqrt (2 * (j : ℝ) + 1) := by
          push_cast; exact Real.sqrt_mul hpi.le _
        rw [hrp_odd, hsq_pi_n]
        have hst_div :
            (((2 * j + 2).factorial : ℝ) /
              (Real.sqrt (2 * ((2 * j + 2 : ℕ) : ℝ)) * (((2 * j + 2 : ℕ) : ℝ) / Real.exp 1) ^ (2 * j + 2))) /
            (((j + 1).factorial : ℝ) /
              (Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1))) =
            (((2 * j + 2).factorial : ℝ) / ((4 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))) *
              (1 / (Real.sqrt 2 * (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1))) := by
          have hsq1 : Real.sqrt (2 * ((2 * j + 2 : ℕ) : ℝ)) =
              Real.sqrt 2 * Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) := by
            rw [← Real.sqrt_mul (by norm_num)]
            congr 1; push_cast; ring
          have hpow_eq : (((2 * j + 2 : ℕ) : ℝ) / Real.exp 1) ^ (2 * j + 2) =
              (4 : ℝ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) *
                (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1) := by
            have := hpow_2j2
            have hdn : (4 : ℝ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) ≠ 0 := by
              positivity
            exact (div_eq_iff hdn).mp this |>.trans (by ring)
          rw [hsq1, hpow_eq]
          have ha : Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have hb : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hc : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
          have hd : (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) ≠ 0 := by positivity
          have he' : (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1) ≠ 0 := by positivity
          field_simp [ha, hb, hc, hd, he', hf2_ne]
        rw [hst_div]
        have hLHS_simp :
            (((2 * j + 2).factorial : ℝ) / ((4 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))) *
              Real.sqrt Real.pi /
            (Real.sqrt Real.pi * Real.sqrt (2 * (j : ℝ) + 1) *
              (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2)) =
            (((2 * j + 2).factorial : ℝ) / ((4 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))) *
              (1 / (Real.sqrt (2 * (j : ℝ) + 1) *
                (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2))) := by
          have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
          have hsn : Real.sqrt (2 * (j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2j1).ne'
          have hrp_ne : (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos (by positivity) _).ne'
          field_simp [hsp, hsn, hrp_ne]
        rw [hLHS_simp, hpow_rat, h2j2_pow, ← hpow_div]
        have hfactor :
            (1 / (Real.sqrt 2 *
              ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
                Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1))))) *
            ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) /
              (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
              Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1)) / Real.sqrt (Real.exp 1)) =
            1 / (Real.sqrt (2 * (j : ℝ) + 1) *
              (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2)) := by
          have h1 : Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1)) / Real.sqrt (Real.exp 1) =
              Real.sqrt 2 * Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) /
                Real.sqrt (2 * (j : ℝ) + 1) := by
            have := hsqrt_comb
            have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have hsqe : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr he).ne'
            have hsqn : Real.sqrt (2 * (j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2j1).ne'
            have hmul := congrArg (fun v => Real.sqrt 2 * v) this
            field_simp [hsq2, hsqe, hsqn] at hmul ⊢
            linarith
          have ha : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hb : Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have hc : (((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos (by positivity) _).ne'
          have hd : (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos (by positivity) _).ne'
          have hn' : Real.sqrt (2 * (j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2j1).ne'
          calc
            (1 / (Real.sqrt 2 *
                ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
                  Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1))))) *
              ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) /
                (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
                Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1)) / Real.sqrt (Real.exp 1))
              = (1 / (Real.sqrt 2 *
                  ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
                    Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1))))) *
                ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) /
                  (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2)) *
                (Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1)) / Real.sqrt (Real.exp 1)) := by ring
            _ = (1 / (Real.sqrt 2 *
                  ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
                    Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1))))) *
                ((((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) /
                  (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2)) *
                (Real.sqrt 2 * Real.sqrt ((2 * (j : ℝ) + 2) / (2 * Real.exp 1)) /
                  Real.sqrt (2 * (j : ℝ) + 1)) := by rw [h1]
            _ = 1 / (Real.sqrt (2 * (j : ℝ) + 1) *
                  (((2 * (j : ℝ) + 1) / (2 * Real.exp 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2)) := by
                field_simp [ha, hb, hc, hd, hn']
        rw [mul_assoc, hfactor]
      simp_rw [hrewrite]
      -- Limit of first factor: stirlingSeq(2j+2) / stirlingSeq(j+1) → √π / √π = 1
      have hst_lim := Stirling.tendsto_stirlingSeq_sqrt_pi
      have hsub1 : Filter.Tendsto (fun j : ℕ => 2 * j + 2) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.mpr (fun b => ?_)
        refine Filter.eventually_atTop.mpr ⟨b, fun j hj => by omega⟩
      have hsub2 : Filter.Tendsto (fun j : ℕ => j + 1) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.mpr (fun b => ?_)
        refine Filter.eventually_atTop.mpr ⟨b, fun j hj => by omega⟩
      have hsub3 : Filter.Tendsto (fun j : ℕ => 2 * j + 1) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.mpr (fun b => ?_)
        refine Filter.eventually_atTop.mpr ⟨b, fun j hj => by omega⟩
      have hfac1 : Filter.Tendsto
          (fun j : ℕ => Stirling.stirlingSeq (2 * j + 2) / Stirling.stirlingSeq (j + 1))
          Filter.atTop (nhds 1) := by
        have h := (hst_lim.comp hsub1).div (hst_lim.comp hsub2)
          (Real.sqrt_pos.mpr Real.pi_pos).ne'
        rwa [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h
      -- Limit of (1 + 1/(2j+1))^(2j+1) → exp 1 via derivative of log at 1
      have hexp_base : Filter.Tendsto (fun m : ℕ => (1 + (1 : ℝ) / (m : ℝ)) ^ m)
          Filter.atTop (nhds (Real.exp 1)) := by
        have hslope := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero
        rw [inv_one] at hslope
        have hinv_nhds : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ))
            Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_
          refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        have hlog_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * Real.log (1 + 1 / (m : ℝ)))
            Filter.atTop (nhds 1) := by
          have hc := hslope.comp hinv_nhds
          refine hc.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
          simp only [Function.comp_apply, smul_eq_mul, Real.log_one, sub_zero, one_div, inv_inv]
        have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
        refine hexp_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
        have hpos : 0 < 1 + (1 : ℝ) / (m : ℝ) := by positivity
        simp only [Function.comp_apply]
        rw [Real.exp_nat_mul, Real.exp_log hpos]
      have hexp_odd : Filter.Tendsto
          (fun j : ℕ => ((1 + 1 / (2 * (j : ℝ) + 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2))
          Filter.atTop (nhds (Real.sqrt (Real.exp 1))) := by
        have hcomp : Filter.Tendsto
            (fun j : ℕ => (1 + 1 / (2 * (j : ℝ) + 1)) ^ (2 * j + 1))
            Filter.atTop (nhds (Real.exp 1)) := by
          have hc := hexp_base.comp hsub3
          refine hc.congr (fun j => ?_)
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hrp := (Real.continuousAt_rpow_const (Real.exp 1) ((1 : ℝ) / 2)
          (Or.inl (Real.exp_pos 1).ne')).tendsto.comp hcomp
        rw [← Real.sqrt_eq_rpow] at hrp
        exact hrp
      have hsqrt_one : Filter.Tendsto
          (fun j : ℕ => Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1)))
          Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / (2 * (j : ℝ) + 1))
            Filter.atTop (nhds 0) := by
          have hnat : Filter.Tendsto (fun j : ℕ => ((2 * j + 1 : ℕ) : ℝ))
              Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.comp hsub3
          have h0 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop hnat
          refine h0.congr (fun j => ?_)
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hadd : Filter.Tendsto (fun j : ℕ => 1 + (1 : ℝ) / (2 * (j : ℝ) + 1))
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add hinv
        have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hadd
        rw [Real.sqrt_one] at hsq
        exact hsq
      have hfac2 : Filter.Tendsto
          (fun j : ℕ => (((1 + 1 / (2 * (j : ℝ) + 1)) ^ (2 * j + 1)) ^ ((1 : ℝ) / 2) *
            Real.sqrt (1 + 1 / (2 * (j : ℝ) + 1))) / Real.sqrt (Real.exp 1))
          Filter.atTop (nhds 1) := by
        have hmul := hexp_odd.mul hsqrt_one
        rw [mul_one] at hmul
        have hdiv := hmul.div_const (Real.sqrt (Real.exp 1))
        rwa [div_self (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'] at hdiv
      have hall := hfac1.mul hfac2
      simpa using hall
    -- From strict decrease and limit 1, conclude 1 < Q(2k+1)
    by_contra hle
    push Not at hle
    have hlt_next : gammaStirlingRatio (2 * (k + 1) + 1) < 1 :=
      lt_of_lt_of_le (hanti k) hle
    have hle_tail : ∀ j : ℕ, k + 1 ≤ j →
        gammaStirlingRatio (2 * j + 1) ≤ gammaStirlingRatio (2 * (k + 1) + 1) :=
      fun j hj => hmono_le (k + 1) j hj
    have hlim_le : (1 : ℝ) ≤ gammaStirlingRatio (2 * (k + 1) + 1) :=
      le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨k + 1, hle_tail⟩)
    linarith

/-! ### Main 5 solution theorems -/

theorem solution_fisher_excluded_ball_and_robust_selectivity_audit :
    StatementFisherExcludedBallAndRobustSelectivityAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n α x y hα
    exact fisherSeparable_iff_not_mem_excludedBall hα x y
  · intro n α b r C V ρm Ycard hα hr hb hbra hC hV hρm0 hY0 hρm hY
    have h2α : 0 < 2 * α := by linarith
    have h2rα : 0 < 2 * r * α := by positivity
    rcases eq_or_lt_of_le hY0 with rfl | hYpos
    · simp only [zero_div, zero_mul, mul_zero]
      positivity
    · have h1 : ρm * (Ycard / (2 * α) ^ n * V) < (C / (r ^ n * V)) * (Ycard / (2 * α) ^ n * V) :=
        mul_lt_mul_of_pos_right hρm (by positivity)
      have h2 : (C / (r ^ n * V)) * (Ycard / (2 * α) ^ n * V) <
          (C / (r ^ n * V)) * (b ^ n / (2 * α) ^ n * V) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        apply mul_lt_mul_of_pos_right _ hV
        exact div_lt_div_of_pos_right hY (by positivity)
      have h3 : (C / (r ^ n * V)) * (b ^ n / (2 * α) ^ n * V) = C * (b / (2 * r * α)) ^ n := by
        rw [div_pow, show (2 * r * α) ^ n = r ^ n * (2 * α) ^ n by rw [← mul_pow]; congr 1; ring]
        field_simp [hV.ne', (pow_pos hr n).ne', (pow_pos h2α n).ne']
      linarith
  · intro n α ρ ξ c xM1 xi hα12 hα1 hρ hξ
    have hα : 0 < α := by linarith
    have h2α : 0 < 2 * α := by linarith
    have h1mα : 0 < 1 - α := by linarith
    set w := xM1 - c
    constructor
    · intro hdist w' hw'
      have hww' : ‖w' - w‖ < ξ * ρ := (div_lt_iff₀ hρ).mp hw'
      rw [neuronRejects_iff_fisher, fisherSeparable_iff_not_mem_excludedBall hα]
      unfold excludedBall
      simp only [Set.mem_ofPred_eq, not_lt]
      have htri : ‖w - (1 / (2 * α)) • (xi - c)‖ - ‖w' - (1 / (2 * α)) • (xi - c)‖ ≤ ‖w' - w‖ := by
        calc ‖w - (1 / (2 * α)) • (xi - c)‖ - ‖w' - (1 / (2 * α)) • (xi - c)‖
            ≤ ‖(w - (1 / (2 * α)) • (xi - c)) - (w' - (1 / (2 * α)) • (xi - c))‖ :=
              norm_sub_norm_le _ _
          _ = ‖w - w'‖ := by congr 1; abel
          _ = ‖w' - w‖ := norm_sub_rev _ _
      linarith
    · constructor
      · intro hdet
        by_contra hlt
        push Not at hlt
        let w' : EuclideanSpace ℝ (Fin n) := (1 / α) • w
        have hw'sub : w' - w = ((1 - α) / α) • w := by
          dsimp only [w']
          symm
          rw [show (1 - α) / α = 1 / α - 1 by field_simp [hα.ne'], sub_smul, one_smul]
        have hw'norm : ‖w' - w‖ / ρ < ξ := by
          rw [hw'sub, norm_smul, Real.norm_of_nonneg (by positivity)]
          rw [div_lt_iff₀ hρ]
          have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (1 - α) / α)
          have hR : (1 - α) / α * (α * ξ / (1 - α) * ρ) = ξ * ρ := by
            field_simp [hα.ne', h1mα.ne']
          linarith
        have hfire := hdet w' hw'norm
        unfold neuronDetects neuronThreshold at hfire
        have hxeq : xM1 = w + c := by dsimp only [w]; abel
        rw [hxeq, inner_add_right] at hfire
        have hfail : inner ℝ w' w = α * inner ℝ w' w' := by
          dsimp only [w']
          rw [inner_smul_left, inner_smul_left, inner_smul_right]
          simp only [RCLike.conj_to_real]
          field_simp [hα.ne']
        linarith
      · intro hwn w' hw'
        have hww' : ‖w' - w‖ < ξ * ρ := (div_lt_iff₀ hρ).mp hw'
        rw [neuronDetects_iff_not_fisher, fisherSeparable_iff_not_mem_excludedBall hα, not_not]
        unfold excludedBall
        simp only [Set.mem_ofPred_eq]
        have hdecomp : w' - (1 / (2 * α)) • w = (w' - w) + (1 - 1 / (2 * α)) • w := by
          rw [sub_smul, one_smul]; abel
        have hcoeff_nn : 0 ≤ 1 - 1 / (2 * α) := by
          rw [sub_nonneg, div_le_one h2α]; linarith
        have hle : ‖w' - (1 / (2 * α)) • w‖ ≤ ‖w' - w‖ + (1 - 1 / (2 * α)) * ‖w‖ := by
          rw [hdecomp]
          calc ‖(w' - w) + (1 - 1 / (2 * α)) • w‖
              ≤ ‖w' - w‖ + ‖(1 - 1 / (2 * α)) • w‖ := norm_add_le _ _
            _ = ‖w' - w‖ + (1 - 1 / (2 * α)) * ‖w‖ := by
                rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        have hξρ : ξ * ρ ≤ ((1 - α) / α) * ‖w‖ := by
          have hmul := mul_le_mul_of_nonneg_left hwn (by positivity : 0 ≤ (1 - α) / α)
          have hL : (1 - α) / α * (α * ξ / (1 - α) * ρ) = ξ * ρ := by
            field_simp [hα.ne', h1mα.ne']
          linarith
        have hsum : ((1 - α) / α) * ‖w‖ + (1 - 1 / (2 * α)) * ‖w‖ = ‖w‖ / (2 * α) := by
          field_simp [hα.ne', h2α.ne']; ring
        linarith
  · intro n α ρ ξ c xM1 hα34 hα1 hρ hξlow hξhi hball
    have hα : 0 < α := by linarith
    have h1mα : 0 < 1 - α := by linarith
    refine ⟨⟨lt_trans (by positivity) hξlow, hξhi⟩, ?_⟩
    set w := xM1 - c
    refine ⟨(1 / α) • w, ?_, ?_⟩
    · have hsub : (1 / α) • w - w = ((1 - α) / α) • w := by
        symm
        rw [show (1 - α) / α = 1 / α - 1 by field_simp [hα.ne'], sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hdiv : ‖w‖ / ρ ≤ 1 := (div_le_one hρ).mpr hball
      calc ((1 - α) / α * ‖w‖) / ρ = ((1 - α) / α) * (‖w‖ / ρ) := by ring
        _ ≤ ((1 - α) / α) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (1 - α) / α := mul_one _
        _ < ξ := hξlow
    · unfold neuronDetects neuronThreshold
      push Not
      have hxeq : xM1 = w + c := by dsimp only [w]; abel
      rw [hxeq, inner_add_right]
      have heq : inner ℝ ((1 / α) • w) w = α * inner ℝ ((1 / α) • w) ((1 / α) • w) := by
        rw [inner_smul_left, inner_smul_left, inner_smul_right]
        simp only [RCLike.conj_to_real]
        field_simp [hα.ne']
      linarith
  · intro n α ξ M ψ hα12 hα1 hξ hξmin _ _ hcap
    have hα : 0 < α := by linarith
    have h1mα : 0 < 1 - α := by linarith
    have hlt1 : ξ < 1 - 1 / (2 * α) := lt_of_lt_of_le hξmin (min_le_left _ _)
    have hlt2 : ξ < (1 - α) / α := lt_of_lt_of_le hξmin (min_le_right _ _)
    refine ⟨by linarith, ?_, by linarith⟩
    rw [div_lt_one h1mα]
    have hmul := mul_lt_mul_of_pos_left hlt2 hα
    rwa [mul_div_cancel₀ _ hα.ne'] at hmul

theorem solution_exponential_capacity_and_gaussian_strong_log_concavity :
    StatementExponentialCapacityAndGaussianStrongLogConcavity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n r ϑ M hr0 hr1 hϑ0 hϑ1 hM
    unfold ballSingleBound
    have hρ : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hρn : 0 < (Real.sqrt (1 - r ^ 2)) ^ n := pow_pos hρ n
    have hmul := (lt_div_iff₀ hρn).mp hM
    linarith
  · intro n r ϑ M hr0 hr1 hϑ0 hϑ1 hM0 hM
    unfold ballAllPairsCap at hM
    unfold ballAllPairsBound
    set ρ := Real.sqrt (1 - r ^ 2)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith)
    set a := r ^ n
    set b := ρ ^ n
    have ha : 0 < a := pow_pos hr0 n
    have hb : 0 < b := pow_pos hρ n
    have ha2 : r ^ (2 * n) = a ^ 2 := by
      dsimp only [a]; rw [mul_comm, pow_mul]
    have hcap_eq : (r / ρ) ^ n * (-1 + Real.sqrt (1 + 2 * ϑ * b / r ^ (2 * n))) =
        (-a + Real.sqrt (a ^ 2 + 2 * ϑ * b)) / b := by
      rw [div_pow, ha2]
      have hsq_rad : a * Real.sqrt (1 + 2 * ϑ * b / a ^ 2) = Real.sqrt (a ^ 2 + 2 * ϑ * b) := by
        calc a * Real.sqrt (1 + 2 * ϑ * b / a ^ 2)
            = Real.sqrt (a ^ 2) * Real.sqrt (1 + 2 * ϑ * b / a ^ 2) := by rw [Real.sqrt_sq ha.le]
          _ = Real.sqrt (a ^ 2 * (1 + 2 * ϑ * b / a ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
          _ = Real.sqrt (a ^ 2 + 2 * ϑ * b) := by congr 1; field_simp [ha.ne']
      calc a / b * (-1 + Real.sqrt (1 + 2 * ϑ * b / a ^ 2))
          = (-a + a * Real.sqrt (1 + 2 * ϑ * b / a ^ 2)) / b := by ring
        _ = (-a + Real.sqrt (a ^ 2 + 2 * ϑ * b)) / b := by rw [hsq_rad]
    rw [hcap_eq] at hM
    have h1 : b * M + a < Real.sqrt (a ^ 2 + 2 * ϑ * b) := by
      have := (lt_div_iff₀ hb).mp hM
      linarith
    have hsq : (b * M + a) ^ 2 < a ^ 2 + 2 * ϑ * b := by
      have hpos_lhs : 0 < b * M + a := by positivity
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (a ^ 2 + 2 * ϑ * b)]) h1
      rwa [Real.sq_sqrt (by positivity)] at this
    have hquad : M * a + (1 / 2 : ℝ) * M ^ 2 * b < ϑ := by
      have h2 : 2 * b * (M * a + (1 / 2 : ℝ) * M ^ 2 * b) < 2 * b * ϑ := by nlinarith
      nlinarith
    have hsub : (1 / 2 : ℝ) * M * (M - 1) * b ≤ (1 / 2 : ℝ) * M ^ 2 * b := by
      have : 0 ≤ (1 / 2 : ℝ) * M * b := by positivity
      linarith
    linarith
  · intro n r F hr hnorm hinner
    by_cases hne : F.offDiag.Nonempty
    · let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
        fun p => inner ℝ p.1 p.2 / inner ℝ p.1 p.1
      let m : ℝ := F.offDiag.sup' hne f
      refine ⟨max 0 m, le_max_left _ _, ?_, ?_⟩
      · refine max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr ?_)
        intro p hp
        rcases Finset.mem_offDiag.mp hp with ⟨hx, hy, hxy⟩
        have hnx : r < ‖p.1‖ := hnorm p.1 hx
        have hnx_pos : 0 < ‖p.1‖ := lt_trans hr hnx
        have hself : inner ℝ p.1 p.1 = ‖p.1‖ ^ 2 := real_inner_self_eq_norm_sq p.1
        have hself_pos : 0 < inner ℝ p.1 p.1 := by rw [hself]; positivity
        dsimp only [f]
        rw [div_lt_one hself_pos, hself]
        have hlt1 : inner ℝ p.1 p.2 < r * ‖p.1‖ := hinner p.1 hx p.2 hy hxy
        have hlt2 : r * ‖p.1‖ < ‖p.1‖ ^ 2 := by nlinarith
        linarith
      · intro x hx y hy hxy
        unfold fisherSeparable
        have hmem : (x, y) ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
        have hle_m : f (x, y) ≤ m := Finset.le_sup' f hmem
        have hle_α : inner ℝ x y / inner ℝ x x ≤ max 0 m := le_trans hle_m (le_max_right _ _)
        have hnx_pos : 0 < ‖x‖ := lt_trans hr (hnorm x hx)
        have hself_pos : 0 < inner ℝ x x := by rw [real_inner_self_eq_norm_sq]; positivity
        exact (div_le_iff₀ hself_pos).mp hle_α
    · refine ⟨0, le_refl _, by norm_num, ?_⟩
      intro x hx y hy hxy
      exact False.elim (hne ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩)
  · unfold ballAllPairsBound
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h1 : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
      rw [hsq]; norm_num [Real.sqrt_div]
    rw [h1]
    have hpow : (1 / Real.sqrt 2) ^ (100 : ℕ) = (1 / 2 : ℝ) ^ (50 : ℕ) := by
      rw [show (100 : ℕ) = 2 * 50 by norm_num, pow_mul, hsq]
    rw [hpow]
    norm_num
  · intro n x y
    unfold gaussianPotential
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
      norm_add_sq_real, norm_sub_sq_real]
    ring

theorem solution_smac_sufficient_condition_and_cube_remark_audit :
    StatementSmACSufficientConditionAndCubeRemarkAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n C r V ρ VS B hC hr hV hB0 hB1 hρ0 hVS0 hρ hVS
    have hVS_le : VS ≤ (B * r) ^ n * V := (div_le_iff₀ hV).mp hVS
    have hmul : ρ * VS ≤ (C / (r ^ n * V)) * ((B * r) ^ n * V) :=
      mul_le_mul hρ hVS_le hVS0 (by positivity)
    have hrhs : (C / (r ^ n * V)) * ((B * r) ^ n * V) = C * B ^ n := by
      rw [mul_pow]
      field_simp [hV.ne', (pow_pos hr n).ne']
    linarith
  · intro n x hn hcoord
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ 1 := by
      calc ∑ i : Fin n, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro i _
            have h1 : ‖x i‖ ≤ 1 / Real.sqrt (n : ℝ) := by simpa [Real.norm_eq_abs] using hcoord i
            have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
            rwa [div_pow, one_pow, Real.sq_sqrt hn_pos.le] at h2
        _ = (n : ℝ) * (1 / (n : ℝ)) := by simp
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    have hnsq : ‖x‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      exact hsum
    nlinarith [norm_nonneg x]
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hGne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hnum_eq : Real.pi ^ ((n : ℝ) / 2) / (4 / (n : ℝ)) ^ ((n : ℝ) / 2) =
        (Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Real.div_rpow (by norm_num) hn_pos.le, Real.div_rpow hpi.le (by norm_num)]
      have h4ne : (4 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hnne : (n : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [h4ne, hnne]
    have hrel : cubeVolRatioExact n = (2 / (n : ℝ)) * cubeGammaMidPrinted n := by
      unfold cubeVolRatioExact cubeGammaMidPrinted
      rw [Real.Gamma_add_one (by positivity)]
      calc (Real.pi ^ ((n : ℝ) / 2) / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2))) /
              (4 / (n : ℝ)) ^ ((n : ℝ) / 2)
          = (2 / (n : ℝ)) * ((Real.pi ^ ((n : ℝ) / 2) / (4 / (n : ℝ)) ^ ((n : ℝ) / 2)) /
              Real.Gamma ((n : ℝ) / 2)) := by
            have h4n : (4 / (n : ℝ)) ^ ((n : ℝ) / 2) ≠ 0 :=
              (Real.rpow_pos_of_pos (by positivity) _).ne'
            field_simp [hn_pos.ne', hGne, h4n]
        _ = (2 / (n : ℝ)) * (((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
              Real.Gamma ((n : ℝ) / 2)) := by rw [hnum_eq]
    have hMpos : 0 < cubeGammaMidPrinted n := by
      unfold cubeGammaMidPrinted
      have h1 : 0 < (Real.pi / 4) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have h2 : 0 < (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      have h3 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      exact div_pos (mul_pos h1 h2) h3
    have hiff : cubeVolRatioExact n < cubeGammaMidPrinted n ↔ 3 ≤ n := by
      rw [hrel]
      constructor
      · intro hlt
        have h1 : (2 / (n : ℝ)) < 1 := by
          have := (mul_lt_iff_lt_one_left hMpos).mp hlt
          exact this
        have h2 : (2 : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp h1
        have h3 : 2 < n := Nat.cast_lt.mp h2
        omega
      · intro h3
        have h2n : 2 < n := by omega
        have h2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast h2n
        have h1 : (2 / (n : ℝ)) < 1 := (div_lt_one hn_pos).mpr h2
        exact (mul_lt_iff_lt_one_left hMpos).mpr h1
    have hstir : cubeStirlingPrinted n = Real.sqrt (n : ℝ) * cubeBoundPrinted n := by
      unfold cubeStirlingPrinted cubeBoundPrinted
      have hpow_rhs : (Real.sqrt (Real.pi * Real.exp 1 / 2)) ^ n =
          (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hpow_lhs : ((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
          ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) =
          (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) hn_pos.le,
          ← Real.div_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [hn_pos.ne', he.ne']
        ring
      have hsq_den : Real.sqrt (4 * Real.pi / (n : ℝ)) =
          2 * Real.sqrt Real.pi / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by norm_num]
      rw [hpow_rhs, hsq_den]
      have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hrp : ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      calc ((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
              (2 * Real.sqrt Real.pi / Real.sqrt (n : ℝ) *
                ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2))
          = (Real.sqrt (n : ℝ) / (2 * Real.sqrt Real.pi)) *
              (((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
                ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2)) := by
            field_simp [hsqpi, hsqn, hrp]
        _ = (Real.sqrt (n : ℝ) / (2 * Real.sqrt Real.pi)) *
              (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) := by rw [hpow_lhs]
        _ = Real.sqrt (n : ℝ) * (1 / (2 * Real.sqrt Real.pi) *
              (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2)) := by ring
    exact ⟨hrel, hiff, hstir⟩
  · intro n hn
    have hstir : cubeStirlingPrinted n = Real.sqrt (n : ℝ) * cubeBoundPrinted n := by
      -- Reuse exact same simplification via previous step
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      unfold cubeStirlingPrinted cubeBoundPrinted
      have hpow_rhs : (Real.sqrt (Real.pi * Real.exp 1 / 2)) ^ n =
          (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hpow_lhs : ((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
          ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) =
          (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) hn_pos.le,
          ← Real.div_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [hn_pos.ne', he.ne']
        ring
      have hsq_den : Real.sqrt (4 * Real.pi / (n : ℝ)) =
          2 * Real.sqrt Real.pi / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by norm_num]
      rw [hpow_rhs, hsq_den]
      have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hrp : ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      calc ((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
              (2 * Real.sqrt Real.pi / Real.sqrt (n : ℝ) *
                ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2))
          = (Real.sqrt (n : ℝ) / (2 * Real.sqrt Real.pi)) *
              (((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
                ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2)) := by
            field_simp [hsqpi, hsqn, hrp]
        _ = (Real.sqrt (n : ℝ) / (2 * Real.sqrt Real.pi)) *
              (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) := by rw [hpow_lhs]
        _ = Real.sqrt (n : ℝ) * (1 / (2 * Real.sqrt Real.pi) *
              (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2)) := by ring
    rw [hstir]
    have hBpos : 0 < cubeBoundPrinted n := by
      unfold cubeBoundPrinted
      have h1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have h2 : 0 < Real.sqrt (Real.pi * Real.exp 1 / 2) :=
        Real.sqrt_pos.mpr (by positivity)
      positivity
    have hsq_gt1 : 1 < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (lt_mul_iff_one_lt_left hBpos).mpr hsq_gt1
  · constructor
    · -- n = 1: cubeBoundPrinted 1 = √(e/2)/2 < 1 = cubeVolRatioExact 1
      unfold cubeBoundPrinted cubeVolRatioExact
      have hG : Real.Gamma ((1 : ℕ) / (2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [show ((1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have h4 : (4 / ((1 : ℕ) : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) = 2 := by
        norm_num [← Real.sqrt_eq_rpow]
      have hpi1 : Real.pi ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi := by
        norm_num [Real.sqrt_eq_rpow]
      rw [hG, h4, hpi1]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hR : (Real.sqrt Real.pi / ((1 / 2 : ℝ) * Real.sqrt Real.pi)) / 2 = 1 := by
        field_simp [hsp]
      rw [hR, pow_one]
      have hL : 1 / (2 * Real.sqrt Real.pi) * Real.sqrt (Real.pi * Real.exp 1 / 2) =
          Real.sqrt (Real.exp 1 / 2) / 2 := by
        rw [show Real.pi * Real.exp 1 / 2 = Real.pi * (Real.exp 1 / 2) by ring,
          Real.sqrt_mul Real.pi_pos.le]
        field_simp [hsp]
      rw [hL]
      have he : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.sqrt (Real.exp 1 / 2) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      linarith
    · -- n = 2: cubeBoundPrinted 2 = √π * e / 4 < π / 2 = cubeVolRatioExact 2
      unfold cubeBoundPrinted cubeVolRatioExact
      have hG : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
        norm_num [Real.Gamma_add_one, Real.Gamma_one]
      rw [hG]
      have hR : (Real.pi ^ (((2 : ℕ) : ℝ) / 2) / 1) / (4 / ((2 : ℕ) : ℝ)) ^ (((2 : ℕ) : ℝ) / 2) =
          Real.pi / 2 := by norm_num
      rw [hR, Real.sq_sqrt (by positivity)]
      have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hL : 1 / (2 * Real.sqrt Real.pi) * (Real.pi * Real.exp 1 / 2) =
          Real.sqrt Real.pi * Real.exp 1 / 4 := by
        have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        field_simp [hsp.ne']
        nlinarith [hpi_sq]
      rw [hL]
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsqpi : (1.7 : ℝ) < Real.sqrt Real.pi := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have hpi_eq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      nlinarith [hpi_eq]
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hQ : 1 < gammaStirlingRatio n := gammaStirlingRatio_gt_one hn
    have hratio : cubeVolRatioExact n = cubeBoundCorrected n / gammaStirlingRatio n := by
      unfold cubeVolRatioExact cubeBoundCorrected gammaStirlingRatio
      have hpow_rhs : (Real.sqrt (Real.pi * Real.exp 1 / 2)) ^ n =
          (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hpow_comb : (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) *
          ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) =
          Real.pi ^ ((n : ℝ) / 2) / (4 / (n : ℝ)) ^ ((n : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.div_rpow hpi.le (by positivity)]
        congr 1
        field_simp [hn_pos.ne', he.ne']
        ring
      rw [hpow_rhs]
      have hGne : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hsqne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hrp1 : ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hrp2 : (4 / (n : ℝ)) ^ ((n : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      calc (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)) /
              (4 / (n : ℝ)) ^ ((n : ℝ) / 2)
          = (Real.pi ^ ((n : ℝ) / 2) / (4 / (n : ℝ)) ^ ((n : ℝ) / 2)) /
              Real.Gamma ((n : ℝ) / 2 + 1) := by field_simp [hGne, hrp2]
        _ = ((Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2) *
              ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2)) /
              Real.Gamma ((n : ℝ) / 2 + 1) := by rw [hpow_comb]
        _ = (1 / Real.sqrt (Real.pi * (n : ℝ)) * (Real.pi * Real.exp 1 / 2) ^ ((n : ℝ) / 2)) /
              (Real.Gamma ((n : ℝ) / 2 + 1) /
                (Real.sqrt (Real.pi * (n : ℝ)) * ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2))) := by
            field_simp [hGne, hsqne, hrp1]
    have hCpos : 0 < cubeBoundCorrected n := by
      unfold cubeBoundCorrected
      have h1 : 0 < Real.sqrt (Real.pi * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 < Real.sqrt (Real.pi * Real.exp 1 / 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    constructor
    · rw [hratio]
      exact (div_lt_self hCpos hQ)
    · unfold cubeBoundCorrected
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hsqle : Real.sqrt Real.pi ≤ Real.sqrt (Real.pi * (n : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hdivle : 1 / Real.sqrt (Real.pi * (n : ℝ)) ≤ 1 / Real.sqrt Real.pi :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpi) hsqle
      exact mul_le_mul_of_nonneg_right hdivle (by positivity)

theorem solution_cluster_cap_volume_orthonormal_margin_and_normal_tail_audit :
    StatementClusterCapVolumeOrthonormalMarginAndNormalTailAudit := by
  have hgauss_int : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    convert h using 1
    ext x; congr 1; ring
  have htail_pos : ∀ z : ℝ, 0 < ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2) := by
    intro z
    have hsub : Set.Ioc z (z + 1) ⊆ Set.Ioi z := fun x hx => hx.1
    let M : ℝ := max |z| |z + 1|
    have hbound : ∀ x ∈ Set.Ioc z (z + 1), Real.exp (-(M ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2) := by
      intro x hx
      apply Real.exp_le_exp.mpr
      have hax : |x| ≤ M := by
        rw [abs_le]
        constructor
        · have := le_max_left |z| |z + 1|
          linarith [neg_abs_le z, hx.1]
        · have := le_max_right |z| |z + 1|
          linarith [le_abs_self (z + 1), hx.2]
      have hxsq : x ^ 2 ≤ M ^ 2 := by
        have := (sq_le_sq₀ (abs_nonneg x) (le_trans (abs_nonneg z) (le_max_left _ _))).mpr hax
        rwa [sq_abs] at this
      linarith
    have h1 : ∫ _x in Set.Ioc z (z + 1), Real.exp (-(M ^ 2) / 2) ≤
        ∫ x in Set.Ioc z (z + 1), Real.exp (-(x ^ 2) / 2) := by
      apply MeasureTheory.setIntegral_mono_on
      · exact MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
      · exact hgauss_int.integrableOn
      · exact measurableSet_Ioc
      · exact hbound
    have h2 : ∫ x in Set.Ioc z (z + 1), Real.exp (-(x ^ 2) / 2) ≤
        ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2) := by
      apply MeasureTheory.setIntegral_mono_set hgauss_int.integrableOn
      · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
      · exact Filter.Eventually.of_forall hsub
    have h3 : ∫ _x in Set.Ioc z (z + 1), Real.exp (-(M ^ 2) / 2) = Real.exp (-(M ^ 2) / 2) := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, Real.volume_Ioc]
      simp
    have hpos : 0 < Real.exp (-(M ^ 2) / 2) := Real.exp_pos _
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n c w x ρ h hw hh hhρ hxc hproj
    have hdecomp : x - (c + h • w) = (x - c) - h • w := by abel
    constructor
    · rw [hdecomp]
      have hsq : ‖(x - c) - h • w‖ ^ 2 < ρ ^ 2 - h ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hh.le, hw, mul_one,
          inner_smul_right, real_inner_comm w (x - c)]
        have hxcsq : ‖x - c‖ ^ 2 ≤ ρ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by linarith)).mpr hxc
        nlinarith
      rw [Real.lt_sqrt (norm_nonneg _)]
      exact hsq
    · rw [hdecomp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw]
      linarith
  · intro n ρ h hh hhρ
    have hρ : 0 < ρ := lt_trans hh hhρ
    have h1mh : 0 < 1 - h ^ 2 / ρ ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hρ)]
      exact (sq_lt_sq₀ hh.le hρ.le).mpr hhρ
    have heq_base : Real.sqrt (ρ ^ 2 - h ^ 2) / ρ = Real.sqrt (1 - h ^ 2 / ρ ^ 2) := by
      calc Real.sqrt (ρ ^ 2 - h ^ 2) / ρ
          = Real.sqrt (ρ ^ 2 - h ^ 2) / Real.sqrt (ρ ^ 2) := by rw [Real.sqrt_sq hρ.le]
        _ = Real.sqrt ((ρ ^ 2 - h ^ 2) / ρ ^ 2) := (Real.sqrt_div (by nlinarith) _).symm
        _ = Real.sqrt (1 - h ^ 2 / ρ ^ 2) := by congr 1; field_simp [hρ.ne']
    have heq : (1 / 2 : ℝ) * (Real.sqrt (ρ ^ 2 - h ^ 2) / ρ) ^ n =
        (1 / 2 : ℝ) * (1 - h ^ 2 / ρ ^ 2) ^ ((n : ℝ) / 2) := by
      rw [heq_base, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1mh.le]
      congr 2; ring
    refine ⟨heq, ?_⟩
    have hexp1 : 1 - h ^ 2 / ρ ^ 2 ≤ Real.exp (-(h ^ 2 / ρ ^ 2)) := by
      have := Real.add_one_le_exp (-(h ^ 2 / ρ ^ 2))
      linarith
    have hrpow : (1 - h ^ 2 / ρ ^ 2) ^ ((n : ℝ) / 2) ≤
        (Real.exp (-(h ^ 2 / ρ ^ 2))) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow h1mh.le hexp1 (by positivity)
    rw [← Real.exp_mul] at hrpow
    have harg : -(h ^ 2 / ρ ^ 2) * ((n : ℝ) / 2) = -(h ^ 2 / (2 * ρ ^ 2)) * (n : ℝ) := by ring
    rw [harg] at hrpow
    linarith
  · intro n k xs hk hunit horth
    set S := ∑ j : Fin k, xs j
    set w := (1 / ‖S‖) • S
    have hS_inner : ∀ i : Fin k, inner ℝ S (xs i) = 1 := by
      intro i
      dsimp only [S]
      rw [sum_inner, Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
      · intro j _ hji; exact horth j i hji
      · intro hni; exact False.elim (hni (Finset.mem_univ i))
    have hS_sq : ‖S‖ ^ 2 = (k : ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      calc inner ℝ S S = ∑ i : Fin k, inner ℝ S (xs i) := by dsimp only [S]; rw [inner_sum]
        _ = ∑ _i : Fin k, (1 : ℝ) := Finset.sum_congr rfl (fun i _ => hS_inner i)
        _ = (k : ℝ) := by simp
    have hS_norm : ‖S‖ = Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg S), hS_sq]
    have hS_pos : 0 < ‖S‖ := by
      rw [hS_norm]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hS_pos.ne']
    have hw_inner : ∀ i : Fin k, inner ℝ w (xs i) = 1 / Real.sqrt (k : ℝ) := by
      intro i
      dsimp only [w]
      rw [inner_smul_left, RCLike.conj_to_real, hS_inner i, hS_norm, mul_one]
    refine ⟨hS_norm, hw_norm, hw_inner, ?_⟩
    intro γ hγ0 hγ1 i
    rw [hw_inner i]
    exact div_lt_div_of_pos_right hγ1 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  · intro z
    unfold printedNormalTailL956 stdNormalTail
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt hpi.le
    have hrel : 1 / (2 * Real.pi) * ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2) =
        1 / Real.sqrt (2 * Real.pi) *
          (1 / Real.sqrt (2 * Real.pi) * ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2)) := by
      rw [← mul_assoc, one_div_mul_one_div, hsq]
    refine ⟨hrel, ?_⟩
    rw [hrel]
    have hstd_pos : 0 < 1 / Real.sqrt (2 * Real.pi) *
        ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2) :=
      mul_pos (by positivity) (htail_pos z)
    have hgt1 : 1 < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
    have hlt1 : 1 / Real.sqrt (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hgt1
    exact (mul_lt_iff_lt_one_left hstd_pos).mpr hlt1
  · have hI0 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2) / 2) = Real.sqrt (2 * Real.pi) / 2 := by
      have h := integral_gaussian_Ioi (1 / 2 : ℝ)
      have heq : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) =
          (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        ext x; congr 1; ring
      rw [heq, h]
      congr 1; congr 1; ring
    have hsqne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hstd0 : stdNormalTail 0 = 1 / 2 := by
      unfold stdNormalTail
      rw [hI0]
      field_simp [hsqne]
    have hpr0 : printedNormalTailL956 0 = 1 / (2 * Real.sqrt (2 * Real.pi)) := by
      unfold printedNormalTailL956
      rw [hI0]
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      field_simp [hsqne]
      nlinarith [hsq]
    have hlt14 : printedNormalTailL956 0 < 1 / 4 := by
      rw [hpr0]
      have hgt2 : 2 < Real.sqrt (2 * Real.pi) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    exact ⟨hstd0, hpr0, hlt14⟩
  · intro z hz
    unfold stdNormalTail
    have hI_le : ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2) ≤ Real.exp (-(z ^ 2) / 2) / z := by
      have htend : Filter.Tendsto (fun R : ℝ => ∫ x in z..R, Real.exp (-(x ^ 2) / 2))
          Filter.atTop (nhds (∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2))) :=
        MeasureTheory.intervalIntegral_tendsto_integral_Ioi z hgauss_int.integrableOn
          Filter.tendsto_id
      apply le_of_tendsto htend
      refine Filter.eventually_atTop.mpr ⟨z, fun R hR => ?_⟩
      have hftc : ∫ x in z..R, (x / z) * Real.exp (-(x ^ 2) / 2) =
          (Real.exp (-(z ^ 2) / 2) - Real.exp (-(R ^ 2) / 2)) / z := by
        have hder : ∀ x ∈ Set.uIcc z R,
            HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2) / z)
              ((x / z) * Real.exp (-(x ^ 2) / 2)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
            have := ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)
            rwa [show -((2 : ℕ) * x ^ (2 - 1)) / 2 = -x by norm_num; ring] at this
          have h2 := (h1.exp.neg).div_const z
          rwa [show -(Real.exp (-(x ^ 2) / 2) * -x) / z = (x / z) * Real.exp (-(x ^ 2) / 2) by ring] at h2
        have hint : IntervalIntegrable (fun x : ℝ => (x / z) * Real.exp (-(x ^ 2) / 2))
            MeasureTheory.volume z R := by
          exact ((continuous_id.div_const z).mul
            (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).intervalIntegrable z R
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
        ring
      have hmono : ∫ x in z..R, Real.exp (-(x ^ 2) / 2) ≤
          ∫ x in z..R, (x / z) * Real.exp (-(x ^ 2) / 2) := by
        apply intervalIntegral.integral_mono_on hR
        · exact (Real.continuous_exp.comp
            ((continuous_pow 2).neg.div_const 2)).intervalIntegrable z R
        · exact ((continuous_id.div_const z).mul
            (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).intervalIntegrable z R
        · intro x hx
          have h1 : 1 ≤ x / z := (one_le_div hz).mpr hx.1
          calc Real.exp (-(x ^ 2) / 2) = 1 * Real.exp (-(x ^ 2) / 2) := (one_mul _).symm
            _ ≤ (x / z) * Real.exp (-(x ^ 2) / 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hposR : 0 < Real.exp (-(R ^ 2) / 2) / z := div_pos (Real.exp_pos _) hz
      have hsub : (Real.exp (-(z ^ 2) / 2) - Real.exp (-(R ^ 2) / 2)) / z =
          Real.exp (-(z ^ 2) / 2) / z - Real.exp (-(R ^ 2) / 2) / z := sub_div _ _ _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hI_le
      (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi))
    have hrhs : 1 / Real.sqrt (2 * Real.pi) * (Real.exp (-(z ^ 2) / 2) / z) =
        Real.exp (-(z ^ 2) / 2) / (z * Real.sqrt (2 * Real.pi)) := by ring
    linarith

theorem solution_oja_norm_invariance_geodesic_arc_and_transient_gap :
    StatementOjaNormInvarianceGeodesicArcAndTransientGap := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n α w S v Tnr hα hT0 hode
    have hnorm_deriv : ∀ t : ℝ,
        HasDerivAt (fun s => ‖w s‖ ^ 2)
          (2 * α * v t * (inner ℝ (w t) (S t)) ^ 2 * (1 - ‖w t‖ ^ 2)) t := by
      intro t
      have hw := (hode t).1.norm_sq
      convert hw using 1
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    -- Integrating factor F(t) = (‖w t‖^2 - 1) * exp(2 * α * Tnr t) has zero derivative
    let F : ℝ → ℝ := fun s => (‖w s‖ ^ 2 - 1) * Real.exp (2 * α * Tnr s)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
      intro t
      have h1 : HasDerivAt (fun s => ‖w s‖ ^ 2 - 1)
          (2 * α * v t * (inner ℝ (w t) (S t)) ^ 2 * (1 - ‖w t‖ ^ 2)) t :=
        (hnorm_deriv t).sub_const 1
      have h2 : HasDerivAt (fun s => Real.exp (2 * α * Tnr s))
          (Real.exp (2 * α * Tnr t) * (2 * α * (v t * (inner ℝ (w t) (S t)) ^ 2))) t :=
        ((hode t).2.const_mul (2 * α)).exp
      have hmul := h1.mul h2
      rwa [show 2 * α * v t * inner ℝ (w t) (S t) ^ 2 * (1 - ‖w t‖ ^ 2) * Real.exp (2 * α * Tnr t) +
          (‖w t‖ ^ 2 - 1) * (Real.exp (2 * α * Tnr t) * (2 * α * (v t * inner ℝ (w t) (S t) ^ 2))) =
          0 by ring] at hmul
    have hF_const : ∀ t : ℝ, F t = F 0 := by
      intro t
      exact is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
        (fun s => (hF_deriv s).deriv) t 0
    intro t
    have hhalf : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖w s‖ ^ 2)
        (α * v t * (inner ℝ (w t) (S t)) ^ 2 * (1 - ‖w t‖ ^ 2)) t := by
      have := (hnorm_deriv t).const_mul (1 / 2 : ℝ)
      rwa [show (1 / 2 : ℝ) * (2 * α * v t * inner ℝ (w t) (S t) ^ 2 * (1 - ‖w t‖ ^ 2)) =
          α * v t * inner ℝ (w t) (S t) ^ 2 * (1 - ‖w t‖ ^ 2) by ring] at this
    have hclosed : ‖w t‖ ^ 2 - 1 = (‖w 0‖ ^ 2 - 1) * Real.exp (-2 * α * Tnr t) := by
      have hFt := hF_const t
      dsimp only [F] at hFt
      rw [hT0, mul_zero, Real.exp_zero, mul_one] at hFt
      have := congrArg (fun u => u * Real.exp (-2 * α * Tnr t)) hFt
      rw [mul_assoc, ← Real.exp_add, show 2 * α * Tnr t + -2 * α * Tnr t = 0 by ring,
        Real.exp_zero, mul_one] at this
      exact this
    refine ⟨hhalf, hclosed, ?_, ?_⟩
    · intro hw0
      have hsq1 : ‖w t‖ ^ 2 = 1 := by rw [hw0] at hclosed; linarith
      nlinarith [norm_nonneg (w t)]
    · intro hw0 hTpos
      have hexp_pos : 0 < Real.exp (-2 * α * Tnr t) := Real.exp_pos _
      have hexp_le1 : Real.exp (-2 * α * Tnr t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have hdiff_nn : 0 ≤ ‖w 0‖ ^ 2 - 1 := by nlinarith
      constructor <;> nlinarith
  · intro n w0 wBar a0 aBar hw0 hwBar hgt ha0 haBar hwn
    have hnorm_exp : a0 ^ 2 + aBar ^ 2 + 2 * a0 * aBar * inner ℝ w0 wBar = 1 := by
      have h1 : ‖a0 • w0 + aBar • wBar‖ ^ 2 = 1 := by rw [hwn, one_pow]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha0,
        Real.norm_of_nonneg haBar, hw0, hwBar, mul_one, mul_one,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
      linarith
    have hcs : inner ℝ w0 wBar ≤ 1 := by
      have := real_inner_le_norm w0 wBar
      rwa [hw0, hwBar, mul_one] at this
    have hsum_ge1 : 1 ≤ a0 + aBar := by
      have hsq : 1 ≤ (a0 + aBar) ^ 2 := by nlinarith [mul_nonneg ha0 haBar]
      nlinarith
    have hγ_pos : 0 < arcGapGamma w0 wBar := by
      unfold arcGapGamma; exact Real.sqrt_pos.mpr (by linarith)
    have hγ_sq : (arcGapGamma w0 wBar) ^ 2 = (1 + inner ℝ w0 wBar) / 2 := by
      unfold arcGapGamma; exact Real.sq_sqrt (by linarith)
    have hsum_le : a0 + aBar ≤ 1 / arcGapGamma w0 wBar := by
      rw [le_div_iff₀ hγ_pos]
      have hsq_le : ((a0 + aBar) * arcGapGamma w0 wBar) ^ 2 ≤ 1 := by
        rw [mul_pow, hγ_sq]
        have h4 : 4 * a0 * aBar ≤ (a0 + aBar) ^ 2 := by nlinarith [sq_nonneg (a0 - aBar)]
        have h1mi : 0 ≤ 1 - inner ℝ w0 wBar := by linarith
        nlinarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ a0 + aBar) hγ_pos.le]
    refine ⟨hsum_ge1, hsum_le, ?_⟩
    intro hacute
    have hprod : 0 ≤ 2 * a0 * aBar * inner ℝ w0 wBar := by positivity
    constructor <;> nlinarith [sq_nonneg a0, sq_nonneg aBar]
  · -- Explicit obtuse-angle counterexample to L987-L989 in ℝ² (β = 2π/3)
    let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let wBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2]
    let a0 : ℝ := 2 / Real.sqrt 3
    let aBar : ℝ := 1 / Real.sqrt 3
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hw0_norm : ‖w0‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [w0]
    have hwBar_norm : ‖wBar‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [wBar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have h1 : (-(1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
        rw [div_pow, hsq3]; norm_num
      rw [h1, Real.sqrt_one]
    have hinner : inner ℝ w0 wBar = -(1 / 2 : ℝ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [w0, wBar]
    have hw_norm : ‖a0 • w0 + aBar • wBar‖ = 1 := by
      have hsq : ‖a0 • w0 + aBar • wBar‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), hw0_norm, hwBar_norm, mul_one, mul_one,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner]
        dsimp only [a0, aBar]
        field_simp [hsq3_pos.ne']
        nlinarith [hsq3]
      nlinarith [norm_nonneg (a0 • w0 + aBar • wBar)]
    have ha0_gt1 : 1 < a0 := by
      dsimp only [a0]
      rw [one_lt_div hsq3_pos]
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact ⟨w0, wBar, a0, aBar, hw0_norm, hwBar_norm, hinner, by positivity, by positivity,
      hw_norm, ha0_gt1⟩
  · intro n Y x0 w0 wBar θ0 θ hcard hx0 hθ hθ0 hw0 hwBar hcond1 hcond2 hcond3
    set S := ∑ x ∈ Y, x
    have herase_card : (Y.erase x0).card = Y.card - 1 := Finset.card_erase_of_mem hx0
    have herase_ne : (Y.erase x0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := congrArg Finset.card hemp
      rw [herase_card, Finset.card_empty] at this
      omega
    have hcard_sub_pos : (0 : ℝ) < (Y.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_le.mpr hcard
      linarith
    have hsum_erase : -((θ0 - θ)) < ∑ x ∈ Y.erase x0, inner ℝ w0 x := by
      have hlt : ∑ _x ∈ Y.erase x0, -((θ0 - θ) / ((Y.card : ℝ) - 1)) <
          ∑ x ∈ Y.erase x0, inner ℝ w0 x := by
        apply Finset.sum_lt_sum_of_nonempty herase_ne
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hmem⟩
        exact hcond2 x hmem hne
      rw [Finset.sum_const, nsmul_eq_mul, herase_card] at hlt
      have hcast : ((Y.card - 1 : ℕ) : ℝ) = (Y.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hlt
      have hsimp : ((Y.card : ℝ) - 1) * -((θ0 - θ) / ((Y.card : ℝ) - 1)) = -(θ0 - θ) := by
        field_simp [hcard_sub_pos.ne']
      rwa [hsimp] at hlt
    have hw0S : θ < inner ℝ w0 S := by
      have hsplit : S = x0 + ∑ x ∈ Y.erase x0, x :=
        (Finset.add_sum_erase Y id hx0).symm
      rw [hsplit, inner_add_right, inner_sum]
      linarith
    have hSne : S ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hw0S
      linarith
    have hSpos : 0 < ‖S‖ := norm_pos_iff.mpr hSne
    have hwBar_norm : ‖wBar‖ = 1 := by
      rw [hwBar, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hSpos.ne']
    have hw0wBar : 0 < inner ℝ w0 wBar := by
      rw [hwBar, inner_smul_right]
      exact mul_pos (by positivity) (lt_trans hθ hw0S)
    have hwBarS : (Y.card : ℝ) * θ < inner ℝ wBar S := by
      dsimp only [S]
      rw [inner_sum]
      have hneY : Y.Nonempty := ⟨x0, hx0⟩
      have hlt : ∑ _x ∈ Y, θ < ∑ x ∈ Y, inner ℝ wBar x :=
        Finset.sum_lt_sum_of_nonempty hneY (fun x hx => hcond3 x hx)
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
    refine ⟨⟨hw0S, hSne, hwBar_norm, hw0wBar⟩, ?_⟩
    intro a0 aBar ha0 haBar hsum1
    have hcard_ge1 : (1 : ℝ) ≤ (Y.card : ℝ) := by
      have : (2 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_le.mpr hcard; linarith
    have hwBarS_gt : θ < inner ℝ wBar S := by nlinarith
    constructor
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      have hcx0 : θ < inner ℝ wBar x0 := hcond3 x0 hx0
      rcases eq_or_lt_of_le ha0 with rfl | ha0pos
      · nlinarith
      · nlinarith
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      rcases eq_or_lt_of_le ha0 with rfl | ha0pos
      · nlinarith
      · nlinarith
  · intro n w0 wBar θ hw0 hwBar hgt hθ
    have hγ_pos : 0 < arcGapGamma w0 wBar := by
      unfold arcGapGamma; exact Real.sqrt_pos.mpr (by linarith)
    have hγ_sq : (arcGapGamma w0 wBar) ^ 2 = (1 + inner ℝ w0 wBar) / 2 := by
      unfold arcGapGamma; exact Real.sq_sqrt (by linarith)
    constructor
    · intro x hx0 hxBar a0 aBar ha0 haBar hwn
      -- Reuse arc sum bounds 1 ≤ a0 + aBar ≤ 1 / γ
      have hnorm_exp : a0 ^ 2 + aBar ^ 2 + 2 * a0 * aBar * inner ℝ w0 wBar = 1 := by
        have h1 : ‖a0 • w0 + aBar • wBar‖ ^ 2 = 1 := by rw [hwn, one_pow]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha0,
          Real.norm_of_nonneg haBar, hw0, hwBar, mul_one, mul_one,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
        linarith
      have hcs : inner ℝ w0 wBar ≤ 1 := by
        have := real_inner_le_norm w0 wBar; rwa [hw0, hwBar, mul_one] at this
      have hsum_ge1 : 1 ≤ a0 + aBar := by
        have : 1 ≤ (a0 + aBar) ^ 2 := by nlinarith [mul_nonneg ha0 haBar]
        nlinarith
      have hsum_le : (a0 + aBar) * arcGapGamma w0 wBar ≤ 1 := by
        have hsq_le : ((a0 + aBar) * arcGapGamma w0 wBar) ^ 2 ≤ 1 := by
          rw [mul_pow, hγ_sq]
          have h4 : 4 * a0 * aBar ≤ (a0 + aBar) ^ 2 := by nlinarith [sq_nonneg (a0 - aBar)]
          nlinarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ a0 + aBar) hγ_pos.le]
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      have hstrict : a0 * inner ℝ w0 x + aBar * inner ℝ wBar x <
          (a0 + aBar) * (arcGapGamma w0 wBar * θ) := by
        rcases eq_or_lt_of_le ha0 with rfl | ha0pos
        · nlinarith
        · nlinarith
      have htop : (a0 + aBar) * (arcGapGamma w0 wBar * θ) ≤ θ := by
        have := mul_le_mul_of_nonneg_right hsum_le hθ.le
        linarith
      linarith
    · intro hne
      have hinner_lt1 : inner ℝ w0 wBar < 1 := by
        have hsub_pos : 0 < ‖w0 - wBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        rw [norm_sub_sq_real, hw0, hwBar] at hsub_pos
        linarith
      have hγ_lt1 : arcGapGamma w0 wBar < 1 := by
        unfold arcGapGamma
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      refine ⟨hγ_lt1, ?_⟩
      intro c hc_lo hc_hi
      have hc_pos : 0 < c := lt_trans hγ_pos hc_lo
      set γ := arcGapGamma w0 wBar
      set wMid := (1 / (2 * γ)) • (w0 + wBar)
      set x := (θ / c) • wMid
      have hsum_sq : ‖w0 + wBar‖ ^ 2 = (2 * γ) ^ 2 := by
        rw [norm_add_sq_real, hw0, hwBar]
        nlinarith [hγ_sq]
      have hwMid_norm : ‖wMid‖ = 1 := by
        dsimp only [wMid]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsum_norm : ‖w0 + wBar‖ = 2 * γ := by
          nlinarith [norm_nonneg (w0 + wBar), hsum_sq]
        rw [hsum_norm, one_div_mul_cancel (by positivity)]
      have hw0_mid : inner ℝ w0 wMid = γ := by
        dsimp only [wMid]
        rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hw0, one_pow]
        have h2γ : 2 * γ ≠ 0 := by positivity
        field_simp [h2γ]
        linarith [hγ_sq]
      have hwBar_mid : inner ℝ wBar wMid = γ := by
        dsimp only [wMid]
        rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hwBar, one_pow,
          real_inner_comm w0 wBar]
        have h2γ : 2 * γ ≠ 0 := by positivity
        field_simp [h2γ]
        linarith [hγ_sq]
      have h0x : inner ℝ w0 x < θ := by
        dsimp only [x]
        rw [inner_smul_right, hw0_mid]
        have : θ / c * γ < θ / c * c := mul_lt_mul_of_pos_left hc_lo (by positivity)
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
      have hBarx : inner ℝ wBar x < θ := by
        dsimp only [x]
        rw [inner_smul_right, hwBar_mid]
        have : θ / c * γ < θ / c * c := mul_lt_mul_of_pos_left hc_lo (by positivity)
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
      have hMidx : θ < inner ℝ wMid x := by
        dsimp only [x]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hwMid_norm, one_pow, mul_one]
        exact (lt_div_iff₀ hc_pos).mpr (by nlinarith)
      exact ⟨hwMid_norm, h0x, hBarx, hMidx⟩

end BioProblems.HighDimSmallNeuralEnsembles
