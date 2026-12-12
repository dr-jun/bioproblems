import BioProblems.Statements.EpilepsyFHNFoldScaling

/-!
# Verified Proofs for FitzHugh–Nagumo Fold Bifurcation & Seizure Variance Scaling

Machine-checked Lean 4 proofs for Meisel C & Kuehn C (2012), *PLoS ONE* 7(2):e30371 (`PMC3281841`):
1. Critical manifold derivative, fold characterization, stability partition & page-2 typo refutation
   (`solution_critical_manifold_and_fold_erratum`).
2. Global equilibrium uniqueness, relaxation-oscillation vs. excitable boundary `b_fold(γ)`, and
   2D FHN Jacobian Hopf bifurcation criterion (`solution_regime_partition_and_hopf_criterion`).
3. Exact Taylor fold factorization and first-principles inverse-square-root variance scaling limit
   (`solution_fold_variance_inverse_sqrt_scaling`).
-/

namespace BioProblems.Proofs.EpilepsyFHNFoldScaling

open BioProblems.Statements.EpilepsyFHNFoldScaling

private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt3_pos
private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma xFoldPos_sq : xFoldPos ^ 2 = 1 / 3 := by
  unfold xFoldPos
  rw [div_pow, one_pow, sq_sqrt3]

private lemma xFoldNeg_sq : xFoldNeg ^ 2 = 1 / 3 := by
  unfold xFoldNeg
  rw [neg_sq, div_pow, one_pow, sq_sqrt3]

theorem solution_critical_manifold_and_fold_erratum : TargetCriticalManifoldAndFoldErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
    have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    exact hid.sub hpow
  · intro x
    unfold c0Deriv
    have hsq : 1 - 3 * x ^ 2 = 0 ↔ x ^ 2 = xFoldPos ^ 2 := by
      rw [xFoldPos_sq]
      constructor <;> intro h <;> linarith
    rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
    rfl
  · constructor
    · unfold yFoldPos c0 xFoldPos
      have h3 : (1 / Real.sqrt 3) ^ 3 = 1 / (3 * Real.sqrt 3) := by
        calc (1 / Real.sqrt 3) ^ 3
            = 1 / (Real.sqrt 3 ^ 2 * Real.sqrt 3) := by ring
          _ = 1 / (3 * Real.sqrt 3) := by rw [sq_sqrt3]
      rw [h3]
      field_simp [sqrt3_ne]
      ring
    · unfold yFoldNeg c0 xFoldNeg
      have h3 : (-(1 / Real.sqrt 3)) ^ 3 = -(1 / (3 * Real.sqrt 3)) := by
        calc (-(1 / Real.sqrt 3)) ^ 3
            = -(1 / (Real.sqrt 3 ^ 2 * Real.sqrt 3)) := by ring
          _ = -(1 / (3 * Real.sqrt 3)) := by rw [sq_sqrt3]
      rw [h3]
      field_simp [sqrt3_ne]
      ring
  · intro x
    have hxp : 0 < xFoldPos := div_pos zero_lt_one sqrt3_pos
    have hxn : xFoldNeg = -xFoldPos := rfl
    constructor
    · unfold c0Deriv
      have h1 : 1 - 3 * x ^ 2 < 0 ↔ xFoldPos ^ 2 < x ^ 2 := by
        rw [xFoldPos_sq]; constructor <;> intro h <;> linarith
      rw [h1, sq_lt_sq, abs_of_pos hxp, lt_abs, hxn]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
    · unfold c0Deriv
      have h1 : 0 < 1 - 3 * x ^ 2 ↔ x ^ 2 < xFoldPos ^ 2 := by
        rw [xFoldPos_sq]; constructor <;> intro h <;> linarith
      rw [h1, sq_lt_sq, abs_of_pos hxp, abs_lt, hxn]
  · intro x hx heq
    have hpow : x ^ (4 : ℕ) = 1 := by
      have h3 : x ^ (3 : ℝ) * x = (x ^ (-(1 : ℝ) / 3)) ^ (3 : ℝ) * x := by
        rw [← heq]
      have hlhs : (x ^ (-(1 : ℝ) / 3)) ^ (3 : ℝ) * x = 1 := by
        rw [← Real.rpow_mul (le_of_lt hx)]
        have hmul : (-(1 : ℝ) / 3) * 3 = -1 := by ring
        rw [hmul, Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt hx)]
      have hrhs : x ^ (3 : ℝ) * x = x ^ (4 : ℕ) := by
        have h3n : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast x 3
        rw [h3n]
        ring
      rw [← hrhs, h3, hlhs]
    have hx1 : x = 1 := by
      have hpos : 0 < x := hx
      have hsq : x ^ 2 = 1 := by
        have : (x ^ 2) ^ 2 = 1 ^ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      nlinarith
    refine ⟨hx1, ?_⟩
    rw [hx1]
    unfold c0Deriv
    norm_num
  · unfold c0Deriv
    have hpos3 : (0 : ℝ) < 3 := by norm_num
    have hsq : ((3 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (3 : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (-(1 : ℝ) / 3)) 2, ← Real.rpow_mul (le_of_lt hpos3)]
      congr 1
      norm_num
    have hmul : 3 * ((3 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (3 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [hsq]
      conv_lhs => arg 1; rw [← Real.rpow_one (3 : ℝ)]
      rw [← Real.rpow_add hpos3]
      congr 1
      norm_num
    rw [hmul]
    have hgt1 : (1 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith

private lemma eqCubic_strictMono {γ b : ℝ} (hγ : 1 < γ) : StrictMono (eqCubic γ b) := by
  intro x y hxy
  unfold eqCubic
  have h1 : x ^ 3 < y ^ 3 := by
    have hfact : y ^ 3 - x ^ 3 = (y - x) * ((y + x / 2) ^ 2 + 3 / 4 * x ^ 2) := by ring
    have hpos : 0 < (y + x / 2) ^ 2 + 3 / 4 * x ^ 2 := by
      by_cases hx0 : x = 0
      · subst hx0; nlinarith
      · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith [sq_nonneg (y + x / 2)]
    have hmul : 0 < (y - x) * ((y + x / 2) ^ 2 + 3 / 4 * x ^ 2) := mul_pos (by linarith) hpos
    linarith
  nlinarith

private lemma eqCubic_eval_xFoldPos (γ b : ℝ) :
    eqCubic γ b xFoldPos = bFold γ + b := by
  unfold eqCubic bFold xFoldPos
  have h3 : (1 / Real.sqrt 3) ^ 3 = 1 / (3 * Real.sqrt 3) := by
    calc (1 / Real.sqrt 3) ^ 3
        = 1 / (Real.sqrt 3 ^ 2 * Real.sqrt 3) := by ring
      _ = 1 / (3 * Real.sqrt 3) := by rw [sq_sqrt3]
  rw [h3]
  field_simp [sqrt3_ne]
  ring

private lemma eqCubic_eval_xFoldNeg (γ b : ℝ) :
    eqCubic γ b xFoldNeg = b - bFold γ := by
  unfold eqCubic bFold xFoldNeg
  have h3 : (-(1 / Real.sqrt 3)) ^ 3 = -(1 / (3 * Real.sqrt 3)) := by
    calc (-(1 / Real.sqrt 3)) ^ 3
        = -(1 / (Real.sqrt 3 ^ 2 * Real.sqrt 3)) := by ring
      _ = -(1 / (3 * Real.sqrt 3)) := by rw [sq_sqrt3]
  rw [h3]
  field_simp [sqrt3_ne]
  ring

theorem solution_regime_partition_and_hopf_criterion : TargetRegimePartitionAndHopfCriterion := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ b hγ
    have hmono : StrictMono (eqCubic γ b) := eqCubic_strictMono hγ
    refine ⟨hmono, ?_⟩
    have hcont : Continuous (eqCubic γ b) := by
      unfold eqCubic; fun_prop
    let M : ℝ := |b| + 1
    have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg b]
    have hM_cube : M ≤ M ^ 3 := by
      have hsq : 1 ≤ M ^ 2 := by nlinarith
      nlinarith
    have hneg : eqCubic γ b (-M) ≤ 0 := by
      unfold eqCubic
      have h1 : (-M) ^ 3 = -(M ^ 3) := by ring
      have h3 : b ≤ |b| := le_abs_self b
      nlinarith
    have hpos : 0 ≤ eqCubic γ b M := by
      unfold eqCubic
      have h3 : -|b| ≤ b := neg_abs_le b
      nlinarith
    have hmem : (0 : ℝ) ∈ Set.Icc (eqCubic γ b (-M)) (eqCubic γ b M) := ⟨hneg, hpos⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
    refine ⟨x, hx, ?_⟩
    intro y hy
    exact hmono.injective (hy.trans hx.symm)
  · intro γ b x hγ hx
    have hmono : StrictMono (eqCubic γ b) := eqCubic_strictMono hγ
    have hlt_neg : x < xFoldNeg ↔ bFold γ < b := by
      rw [← hmono.lt_iff_lt, hx, eqCubic_eval_xFoldNeg]
      constructor <;> intro h <;> linarith
    have hgt_neg : xFoldNeg < x ↔ b < bFold γ := by
      rw [← hmono.lt_iff_lt, hx, eqCubic_eval_xFoldNeg]
      constructor <;> intro h <;> linarith
    have hlt_pos : x < xFoldPos ↔ -bFold γ < b := by
      rw [← hmono.lt_iff_lt, hx, eqCubic_eval_xFoldPos]
      constructor <;> intro h <;> linarith
    have hgt_pos : xFoldPos < x ↔ b < -bFold γ := by
      rw [← hmono.lt_iff_lt, hx, eqCubic_eval_xFoldPos]
      constructor <;> intro h <;> linarith
    refine ⟨?_, hlt_neg, hgt_pos⟩
    rw [hgt_neg, hlt_pos, abs_lt]
    tauto
  · intro ε γ x hε hγ
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    refine ⟨?_, ?_, ?_⟩
    · unfold fhnJacDet
      exact div_pos (by nlinarith [sq_nonneg x]) hε
    · unfold fhnJacTrace
      rw [sub_eq_zero, div_eq_one_iff_eq hε_ne]
      constructor <;> intro h <;> linarith
    · intro hbranch
      unfold fhnJacTrace
      have hsq_ge : 1 / 3 ≤ x ^ 2 := by
        rcases hbranch with hle | hge
        · have hxp : 0 < xFoldPos := div_pos zero_lt_one sqrt3_pos
          have habs : xFoldPos ≤ -x := by unfold xFoldNeg at hle; unfold xFoldPos; linarith
          have : xFoldPos ^ 2 ≤ (-x) ^ 2 := by nlinarith
          rw [xFoldPos_sq, neg_sq] at this
          exact this
        · have hxp : 0 < xFoldPos := div_pos zero_lt_one sqrt3_pos
          have : xFoldPos ^ 2 ≤ x ^ 2 := by nlinarith
          rw [xFoldPos_sq] at this
          exact this
      have hdiv_le : (1 - 3 * x ^ 2) / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε)
      linarith

private lemma fold_y_factor (u : ℝ) :
    c0 (xFoldNeg - u) - yFoldNeg = u ^ 2 * (Real.sqrt 3 + u) := by
  unfold yFoldNeg c0 xFoldNeg
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have h1 : (-(1 / Real.sqrt 3) - u) - (-(1 / Real.sqrt 3) - u) ^ 3 -
      (-(1 / Real.sqrt 3) - (-(1 / Real.sqrt 3)) ^ 3) =
      u * (3 * (1 / Real.sqrt 3) ^ 2 - 1) + 3 * (1 / Real.sqrt 3) * u ^ 2 + u ^ 3 := by ring
  rw [h1]
  have hterm1 : 3 * (1 / Real.sqrt 3) ^ 2 - 1 = 0 := by
    rw [div_pow, one_pow, hsq]; ring
  have hterm2 : 3 * (1 / Real.sqrt 3) = Real.sqrt 3 := by
    field_simp [sqrt3_ne]
    linarith
  rw [hterm1, hterm2]
  ring

private lemma fold_restoring_factor (u : ℝ) :
    3 * (xFoldNeg - u) ^ 2 - 1 = u * (2 * Real.sqrt 3 + 3 * u) := by
  unfold xFoldNeg
  have h1 : 3 * (-(1 / Real.sqrt 3) - u) ^ 2 - 1 =
      (3 * (1 / Real.sqrt 3) ^ 2 - 1) + 2 * (3 * (1 / Real.sqrt 3)) * u + 3 * u ^ 2 := by ring
  rw [h1]
  have hterm1 : 3 * (1 / Real.sqrt 3) ^ 2 - 1 = 0 := by
    rw [div_pow, one_pow, sq_sqrt3]; ring
  have hterm2 : 3 * (1 / Real.sqrt 3) = Real.sqrt 3 := by
    field_simp [sqrt3_ne]
    linarith [sq_sqrt3]
  rw [hterm1, hterm2]
  ring

private lemma fold_product_identity {ε σ u : ℝ} (hu : 0 < u) :
    Real.sqrt (c0 (xFoldNeg - u) - yFoldNeg) * ouVariance ε σ (xFoldNeg - u) =
      (σ ^ 2 / (2 * ε ^ 2)) * (Real.sqrt (Real.sqrt 3 + u) / (2 * Real.sqrt 3 + 3 * u)) := by
  rw [fold_y_factor u]
  unfold ouVariance
  rw [fold_restoring_factor u]
  have hsq : Real.sqrt (u ^ 2 * (Real.sqrt 3 + u)) = u * Real.sqrt (Real.sqrt 3 + u) := by
    rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq (le_of_lt hu)]
  rw [hsq]
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hden_ne : 2 * Real.sqrt 3 + 3 * u ≠ 0 := ne_of_gt (by linarith [sqrt3_pos])
  field_simp [hu_ne, hden_ne]

theorem solution_fold_variance_inverse_sqrt_scaling : TargetFoldVarianceInverseSqrtScaling := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    exact ⟨fold_y_factor u, fold_restoring_factor u⟩
  · intro ε σ u hε hσ hu
    have hid := fold_product_identity (ε := ε) (σ := σ) hu
    refine ⟨hid, ?_⟩
    rw [hid]
    unfold variancePrefactor
    have hcoeff_pos : 0 < σ ^ 2 / (2 * ε ^ 2) :=
      div_pos (sq_pos_of_pos hσ) (by positivity)
    have hrew : σ ^ 2 / (4 * Real.sqrt (Real.sqrt 3) * ε ^ 2) =
        (σ ^ 2 / (2 * ε ^ 2)) * (Real.sqrt (Real.sqrt 3) / (2 * Real.sqrt 3)) := by
      have hss_pos : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.mpr sqrt3_pos
      have hss_ne : Real.sqrt (Real.sqrt 3) ≠ 0 := ne_of_gt hss_pos
      have hss_sq : Real.sqrt (Real.sqrt 3) ^ 2 = Real.sqrt 3 := Real.sq_sqrt (le_of_lt sqrt3_pos)
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp [hss_ne, sqrt3_ne, hε_ne]
      linarith
    rw [hrew]
    refine mul_lt_mul_of_pos_left ?_ hcoeff_pos
    have hden1 : 0 < 2 * Real.sqrt 3 + 3 * u := by linarith [sqrt3_pos]
    have hden2 : 0 < 2 * Real.sqrt 3 := by linarith [sqrt3_pos]
    rw [div_lt_div_iff₀ hden1 hden2]
    have hlt_sq : (Real.sqrt (Real.sqrt 3 + u) * (2 * Real.sqrt 3)) ^ 2 <
        (Real.sqrt (Real.sqrt 3) * (2 * Real.sqrt 3 + 3 * u)) ^ 2 := by
      have hL : (Real.sqrt (Real.sqrt 3 + u) * (2 * Real.sqrt 3)) ^ 2 =
          (Real.sqrt 3 + u) * (2 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith [sqrt3_pos])]
      have hR : (Real.sqrt (Real.sqrt 3) * (2 * Real.sqrt 3 + 3 * u)) ^ 2 =
          Real.sqrt 3 * (2 * Real.sqrt 3 + 3 * u) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt sqrt3_pos)]
      rw [hL, hR]
      have hdiff : Real.sqrt 3 * (2 * Real.sqrt 3 + 3 * u) ^ 2 -
          (Real.sqrt 3 + u) * (2 * Real.sqrt 3) ^ 2 =
          8 * (Real.sqrt 3 ^ 2) * u + 9 * Real.sqrt 3 * u ^ 2 := by ring
      rw [sq_sqrt3] at hdiff
      have h3 : Real.sqrt 3 > 0 := sqrt3_pos
      nlinarith [sq_nonneg u]
    have hpos_r : 0 ≤ Real.sqrt (Real.sqrt 3) * (2 * Real.sqrt 3 + 3 * u) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (Real.sqrt 3 + u) * (2 * Real.sqrt 3))]
  · intro ε σ hε _
    have hcongr :
        (fun u : ℝ => Real.sqrt (c0 (xFoldNeg - u) - yFoldNeg) * ouVariance ε σ (xFoldNeg - u)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun u : ℝ => (σ ^ 2 / (2 * ε ^ 2)) * (Real.sqrt (Real.sqrt 3 + u) / (2 * Real.sqrt 3 + 3 * u))) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact fold_product_identity hu
    rw [Filter.tendsto_congr' hcongr]
    have hval : (σ ^ 2 / (2 * ε ^ 2)) * (Real.sqrt (Real.sqrt 3 + 0) / (2 * Real.sqrt 3 + 3 * 0)) =
        variancePrefactor ε σ := by
      unfold variancePrefactor
      simp only [add_zero, mul_zero]
      have hss_pos : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.mpr sqrt3_pos
      have hss_ne : Real.sqrt (Real.sqrt 3) ≠ 0 := ne_of_gt hss_pos
      have hss_sq : Real.sqrt (Real.sqrt 3) ^ 2 = Real.sqrt 3 := Real.sq_sqrt (le_of_lt sqrt3_pos)
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp [hss_ne, sqrt3_ne, hε_ne]
      linarith
    rw [← hval]
    have hcont : ContinuousAt
        (fun u : ℝ => (σ ^ 2 / (2 * ε ^ 2)) * (Real.sqrt (Real.sqrt 3 + u) / (2 * Real.sqrt 3 + 3 * u))) 0 := by
      refine ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.div ?_ ?_ (by simp)
      · exact (continuousAt_const.add continuousAt_id).sqrt
      · exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end BioProblems.Proofs.EpilepsyFHNFoldScaling
