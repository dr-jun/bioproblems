import BioProblems.Statements.RecurrentNeuralCRNApproximation

/-!
# Proofs for Recurrent Neural Chemical Reaction Networks that Approximate Arbitrary Dynamics

Complete machine-checked Lean 4 proofs for Alexander Dack, Benjamin Qureshi, Thomas E. Ouldridge,
and Tomislav Plesa (2026), *Cell Systems* 17(5):101572, arXiv:2406.03456.
-/

namespace BioProblems.RecurrentNeuralCRNApproximation

private lemma sigmaGamma_pos {gamma : ℝ} (hgamma : 0 < gamma) (z : ℝ) :
    0 < sigmaGamma gamma z := by
  unfold sigmaGamma
  have hrad : z ^ 2 < z ^ 2 + 4 * gamma := by linarith
  have hsqrt_gt : |z| < Real.sqrt (z ^ 2 + 4 * gamma) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg z) hrad
  have hneg : -z ≤ |z| := neg_le_abs z
  linarith

private lemma sigmaGamma_root {gamma : ℝ} (hgamma : 0 < gamma) (z : ℝ) :
    perceptronRHS gamma z (sigmaGamma gamma z) = 0 := by
  unfold perceptronRHS sigmaGamma
  have hsq : Real.sqrt (z ^ 2 + 4 * gamma) ^ 2 = z ^ 2 + 4 * gamma :=
    Real.sq_sqrt (by positivity)
  nlinarith

private lemma sigmaGamma_mul_neg {gamma : ℝ} (hgamma : 0 < gamma) (z : ℝ) :
    sigmaGamma gamma z * sigmaGamma gamma (-z) = gamma := by
  unfold sigmaGamma
  have hsq : Real.sqrt (z ^ 2 + 4 * gamma) ^ 2 = z ^ 2 + 4 * gamma :=
    Real.sq_sqrt (by positivity)
  have heq : (-z) ^ 2 + 4 * gamma = z ^ 2 + 4 * gamma := by ring
  rw [heq]
  nlinarith

private lemma sigmaGamma_sub_neg (gamma z : ℝ) :
    sigmaGamma gamma z - sigmaGamma gamma (-z) = z := by
  unfold sigmaGamma
  have heq : (-z) ^ 2 + 4 * gamma = z ^ 2 + 4 * gamma := by ring
  rw [heq]
  ring

private lemma perceptronRHS_factor {gamma : ℝ} (hgamma : 0 < gamma) (z y : ℝ) :
    perceptronRHS gamma z y = -(y - sigmaGamma gamma z) * (y + sigmaGamma gamma (-z)) := by
  unfold perceptronRHS
  have hmul := sigmaGamma_mul_neg hgamma z
  have hsub := sigmaGamma_sub_neg gamma z
  linear_combination -hmul - y * hsub

theorem solution_chemical_activation_and_non_polynomiality :
    StatementChemicalActivationAndNonPolynomiality := by
  intro gamma hgamma
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hpos : 0 < sigmaGamma gamma z := sigmaGamma_pos hgamma z
    have hpos_neg : 0 < sigmaGamma gamma (-z) := sigmaGamma_pos hgamma (-z)
    have hroot : perceptronRHS gamma z (sigmaGamma gamma z) = 0 := sigmaGamma_root hgamma z
    have hmul : sigmaGamma gamma z * sigmaGamma gamma (-z) = gamma := sigmaGamma_mul_neg hgamma z
    have hsub : sigmaGamma gamma z - sigmaGamma gamma (-z) = z := sigmaGamma_sub_neg gamma z
    have hrad_pos : 0 < z ^ 2 + 4 * gamma := by positivity
    have hsqrt_pos : 0 < Real.sqrt (z ^ 2 + 4 * gamma) := Real.sqrt_pos.mpr hrad_pos
    have hsqrt_sq : Real.sqrt (z ^ 2 + 4 * gamma) ^ 2 = z ^ 2 + 4 * gamma :=
      Real.sq_sqrt (le_of_lt hrad_pos)
    have hderiv : HasDerivAt (sigmaGamma gamma)
        (sigmaGamma gamma z / Real.sqrt (z ^ 2 + 4 * gamma)) z := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 4 * gamma) (2 * z) z := by
        simpa using (hasDerivAt_pow 2 z).add_const (4 * gamma)
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4 * gamma))
          ((2 * z) / (2 * Real.sqrt (z ^ 2 + 4 * gamma))) z :=
        h1.sqrt (ne_of_gt hrad_pos)
      have h3 : HasDerivAt (fun t : ℝ => (t + Real.sqrt (t ^ 2 + 4 * gamma)) / 2)
          ((1 + (2 * z) / (2 * Real.sqrt (z ^ 2 + 4 * gamma))) / 2) z :=
        ((hasDerivAt_id z).add h2).div_const 2
      have hval : (1 + (2 * z) / (2 * Real.sqrt (z ^ 2 + 4 * gamma))) / 2 =
          sigmaGamma gamma z / Real.sqrt (z ^ 2 + 4 * gamma) := by
        unfold sigmaGamma
        have hsne : Real.sqrt (z ^ 2 + 4 * gamma) ≠ 0 := ne_of_gt hsqrt_pos
        field_simp [hsne]
        ring
      rw [hval] at h3
      exact h3
    refine ⟨hpos, hroot, ?_, hmul, hsub, ?_, ?_, hderiv, ?_, ?_⟩
    · intro y hy
      rw [perceptronRHS_factor hgamma z y]
      constructor
      · intro h0
        have hpos_sum : 0 < y + sigmaGamma gamma (-z) := by linarith
        have hmul0 : (y - sigmaGamma gamma z) * (y + sigmaGamma gamma (-z)) = 0 := by linarith
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · linarith
        · linarith
      · intro hyeq
        rw [hyeq]
        ring
    · rw [max_lt_iff]
      refine ⟨?_, hpos⟩
      linarith
    · have hsg_le : sigmaGamma gamma z ≤ max z 0 + Real.sqrt gamma := by
        have hsg0 : 0 ≤ Real.sqrt gamma := Real.sqrt_nonneg gamma
        have hsqg : Real.sqrt gamma ^ 2 = gamma := Real.sq_sqrt (le_of_lt hgamma)
        rcases le_or_gt 0 z with hz | hz
        · rw [max_eq_left hz]
          unfold sigmaGamma
          have hle : Real.sqrt (z ^ 2 + 4 * gamma) ≤ z + 2 * Real.sqrt gamma := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ z + 2 * Real.sqrt gamma)]
            apply Real.sqrt_le_sqrt
            nlinarith
          linarith
        · rw [max_eq_right (le_of_lt hz)]
          unfold sigmaGamma
          have hle : Real.sqrt (z ^ 2 + 4 * gamma) ≤ -z + 2 * Real.sqrt gamma := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ -z + 2 * Real.sqrt gamma)]
            apply Real.sqrt_le_sqrt
            nlinarith
          linarith
      exact hsg_le
    · exact div_pos hpos hsqrt_pos
    · rw [div_lt_one hsqrt_pos]
      unfold sigmaGamma
      have habs : z < Real.sqrt (z ^ 2 + 4 * gamma) := by
        have h1 : |z| < Real.sqrt (z ^ 2 + 4 * gamma) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)
        exact lt_of_le_of_lt (le_abs_self z) h1
      linarith
  · unfold sigmaGamma
    rw [max_self]
    have h4 : Real.sqrt ((0 : ℝ) ^ 2 + 4 * gamma) = 2 * Real.sqrt gamma := by
      have h1 : (0 : ℝ) ^ 2 + 4 * gamma = 2 ^ 2 * gamma := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h4]
    ring
  · intro p
    by_contra hall
    push Not at hall
    have hpoly_eq : p * (p - Polynomial.X) = Polynomial.C gamma := by
      apply Polynomial.funext
      intro z
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hall z]
      have hroot := sigmaGamma_root hgamma z
      unfold perceptronRHS at hroot
      linarith
    have hCne : Polynomial.C gamma ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : Polynomial ℝ => q.coeff 0) h0
      simp at h1
      linarith
    have hpne : p ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpoly_eq
      exact hCne hpoly_eq.symm
    have hpxne : p - Polynomial.X ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpoly_eq
      exact hCne hpoly_eq.symm
    have hdeg_sum : p.natDegree + (p - Polynomial.X).natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hpne hpxne, hpoly_eq, Polynomial.natDegree_C]
    have hp0 : p.natDegree = 0 := by omega
    have hpx0 : (p - Polynomial.X).natDegree = 0 := by omega
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
    have hcoeff1 : (p - Polynomial.X).coeff 1 = -1 := by
      rw [hpC]
      simp
    have hcoeff1_zero : (p - Polynomial.X).coeff 1 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    linarith

theorem solution_fast_perceptron_stability_and_closed_form_flow :
    StatementFastPerceptronStabilityAndClosedFormFlow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    unfold massActionSignRate
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · rw [if_pos hc, abs_of_neg hc]
      ring
    · simp
    · rw [if_neg (not_lt.mpr (le_of_lt hc)), if_neg (ne_of_gt hc), abs_of_pos hc]
      ring
  · intro gamma z hgamma
    have hderiv : HasDerivAt (perceptronRHS gamma z) (z - 2 * sigmaGamma gamma z) (sigmaGamma gamma z) := by
      unfold perceptronRHS
      have h1 : HasDerivAt (fun y : ℝ => gamma + z * y) z (sigmaGamma gamma z) := by
        simpa using (hasDerivAt_id (sigmaGamma gamma z)).const_mul z |>.const_add gamma
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * sigmaGamma gamma z) (sigmaGamma gamma z) := by
        simpa using hasDerivAt_pow 2 (sigmaGamma gamma z)
      exact h1.sub h2
    have heq : z - 2 * sigmaGamma gamma z = -Real.sqrt (z ^ 2 + 4 * gamma) := by
      unfold sigmaGamma
      ring
    have hle : -Real.sqrt (z ^ 2 + 4 * gamma) ≤ -2 * Real.sqrt gamma := by
      have h1 : 2 * Real.sqrt gamma = Real.sqrt (4 * gamma) := by
        have h4 : (4 : ℝ) * gamma = 2 ^ 2 * gamma := by ring
        rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [neg_mul, h1]
      have h2 : Real.sqrt (4 * gamma) ≤ Real.sqrt (z ^ 2 + 4 * gamma) :=
        Real.sqrt_le_sqrt (by nlinarith)
      linarith
    exact ⟨hderiv, heq, hle⟩
  · intro gamma z y hgamma hy
    have hfac := perceptronRHS_factor hgamma z y
    have hmul := sigmaGamma_mul_neg hgamma z
    have hpos := sigmaGamma_pos hgamma z
    have hneg_eq : sigmaGamma gamma (-z) = gamma / sigmaGamma gamma z := by
      field_simp [ne_of_gt hpos]
      linarith
    refine ⟨?_, ?_⟩
    · rw [hfac]
      ring
    · rw [hfac]
      have hle_sum : gamma / sigmaGamma gamma z ≤ y + sigmaGamma gamma (-z) := by
        rw [hneg_eq]
        linarith
      nlinarith [sq_nonneg (y - sigmaGamma gamma z)]
  · intro gamma z b hgamma hb
    set r := Real.sqrt (z ^ 2 + 4 * gamma)
    set yStar := (z + r) / 2
    set yNeg := (z - r) / 2
    have hrad_pos : 0 < z ^ 2 + 4 * gamma := by positivity
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
    have hr_sq : r ^ 2 = z ^ 2 + 4 * gamma := Real.sq_sqrt (le_of_lt hrad_pos)
    have hyStar_eq : yStar = sigmaGamma gamma z := rfl
    have hyStar_pos : 0 < yStar := by rw [hyStar_eq]; exact sigmaGamma_pos hgamma z
    have hyNeg_neg : yNeg < 0 := by
      have h1 : yStar * (-yNeg) = gamma := by
        dsimp only [yStar, yNeg]
        nlinarith [hr_sq]
      nlinarith
    have hprod_neg : yStar * (-yNeg) = gamma := by
      dsimp only [yStar, yNeg]
      nlinarith [hr_sq]
    have hdiff : yStar - yNeg = r := by dsimp only [yStar, yNeg]; ring
    have hsum : yStar + yNeg = z := by dsimp only [yStar, yNeg]; ring
    have hD_lower : ∀ tau : ℝ, 0 ≤ tau →
        gamma / yStar ≤ (b - yNeg) - (b - yStar) * Real.exp (-r * tau) := by
      intro tau htau
      have hexp_le : Real.exp (-r * tau) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      have hexp_pos : 0 < Real.exp (-r * tau) := Real.exp_pos _
      have hrewrite : (b - yNeg) - (b - yStar) * Real.exp (-r * tau) =
          (b - yNeg) * (1 - Real.exp (-r * tau)) + r * Real.exp (-r * tau) := by
        rw [← hdiff]; ring
      have hgy : gamma / yStar = -yNeg := by
        field_simp [ne_of_gt hyStar_pos]
        linarith
      rw [hrewrite, hgy]
      have h1 : -yNeg ≤ b - yNeg := by linarith
      have h2 : -yNeg ≤ r := by linarith
      nlinarith
    have hD_pos : ∀ tau : ℝ, 0 ≤ tau →
        0 < (b - yNeg) - (b - yStar) * Real.exp (-r * tau) := by
      intro tau htau
      have hlo := hD_lower tau htau
      have hgy_pos : 0 < gamma / yStar := div_pos hgamma hyStar_pos
      linarith
    have hflow0 : fastPerceptronFlow gamma z b 0 = b := by
      unfold fastPerceptronFlow
      dsimp only
      simp only [mul_zero, Real.exp_zero, mul_one]
      have hrne : (b - yNeg) - (b - yStar) ≠ 0 := by
        have : (b - yNeg) - (b - yStar) = r := by rw [← hdiff]; ring
        rw [this]
        exact ne_of_gt hr_pos
      have hnum : yStar * (b - yNeg) - yNeg * (b - yStar) = b * ((b - yNeg) - (b - yStar)) := by
        ring
      change (yStar * (b - yNeg) - yNeg * (b - yStar)) / ((b - yNeg) - (b - yStar)) = b
      rw [hnum, mul_div_cancel_right₀ b hrne]
    have hflow_nonneg : ∀ tau : ℝ, 0 ≤ tau → 0 ≤ fastPerceptronFlow gamma z b tau := by
      intro tau htau
      unfold fastPerceptronFlow
      dsimp only
      change 0 ≤ (yStar * (b - yNeg) - yNeg * (b - yStar) * Real.exp (-r * tau)) /
        ((b - yNeg) - (b - yStar) * Real.exp (-r * tau))
      apply div_nonneg
      · have hexp_le : Real.exp (-r * tau) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        have hexp_pos : 0 < Real.exp (-r * tau) := Real.exp_pos _
        have hrew : yStar * (b - yNeg) - yNeg * (b - yStar) * Real.exp (-r * tau) =
            b * (yStar - yNeg * Real.exp (-r * tau)) +
              (yStar * (-yNeg)) * (1 - Real.exp (-r * tau)) := by ring
        rw [hrew, hprod_neg]
        have hterm1 : 0 < yStar - yNeg * Real.exp (-r * tau) := by nlinarith
        have hterm2 : 0 ≤ gamma * (1 - Real.exp (-r * tau)) := by nlinarith
        nlinarith
      · exact le_of_lt (hD_pos tau htau)
    have hflow_deriv : ∀ tau : ℝ, 0 ≤ tau →
        HasDerivAt (fastPerceptronFlow gamma z b)
          (perceptronRHS gamma z (fastPerceptronFlow gamma z b tau)) tau := by
      intro tau htau
      have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-r * s)) (-r * Real.exp (-r * tau)) tau := by
        have hlin : HasDerivAt (fun s : ℝ => -r * s) (-r) tau := by
          simpa using (hasDerivAt_id tau).const_mul (-r)
        simpa [mul_comm] using hlin.exp
      have hN_d : HasDerivAt
          (fun s : ℝ => yStar * (b - yNeg) - yNeg * (b - yStar) * Real.exp (-r * s))
          (r * yNeg * (b - yStar) * Real.exp (-r * tau)) tau := by
        refine ((hexp_d.const_mul (yNeg * (b - yStar))).const_sub (yStar * (b - yNeg))).congr_deriv ?_
        ring
      have hD_d : HasDerivAt
          (fun s : ℝ => (b - yNeg) - (b - yStar) * Real.exp (-r * s))
          (r * (b - yStar) * Real.exp (-r * tau)) tau := by
        refine ((hexp_d.const_mul (b - yStar)).const_sub (b - yNeg)).congr_deriv ?_
        ring
      have hDne : (b - yNeg) - (b - yStar) * Real.exp (-r * tau) ≠ 0 := ne_of_gt (hD_pos tau htau)
      have hq := hN_d.div hD_d hDne
      change HasDerivAt
        (fun s : ℝ =>
          (yStar * (b - yNeg) - yNeg * (b - yStar) * Real.exp (-r * s)) /
            ((b - yNeg) - (b - yStar) * Real.exp (-r * s)))
        (perceptronRHS gamma z (fastPerceptronFlow gamma z b tau)) tau
      refine hq.congr_deriv ?_
      unfold perceptronRHS fastPerceptronFlow
      dsimp only
      set e := Real.exp (-r * tau)
      set Nv := yStar * (b - yNeg) - yNeg * (b - yStar) * e
      set Dv := (b - yNeg) - (b - yStar) * e
      have hDvne : Dv ≠ 0 := hDne
      field_simp [hDvne]
      have h1 : gamma * Dv ^ 2 + z * Nv * Dv - Nv ^ 2 = -(Nv - yStar * Dv) * (Nv - yNeg * Dv) := by
        linear_combination -Dv ^ 2 * hprod_neg - Nv * Dv * hsum
      have h2 : Nv - yStar * Dv = r * (b - yStar) * e := by
        dsimp only [Nv, Dv]
        linear_combination (b - yStar) * e * hdiff
      linear_combination (Nv - yNeg * Dv) * h2 - h1
    have hflow_bound : ∀ tau : ℝ, 0 ≤ tau →
        |fastPerceptronFlow gamma z b tau - sigmaGamma gamma z| ≤
          (r * yStar / gamma) * |b - sigmaGamma gamma z| * Real.exp (-r * tau) := by
      intro tau htau
      have hsub_eq : fastPerceptronFlow gamma z b tau - yStar =
          (r * (b - yStar) * Real.exp (-r * tau)) /
            ((b - yNeg) - (b - yStar) * Real.exp (-r * tau)) := by
        unfold fastPerceptronFlow
        dsimp only
        set e := Real.exp (-r * tau)
        have hDne : (b - yNeg) - (b - yStar) * e ≠ 0 := ne_of_gt (hD_pos tau htau)
        change (yStar * (b - yNeg) - yNeg * (b - yStar) * e) /
            ((b - yNeg) - (b - yStar) * e) - yStar = (r * (b - yStar) * e) / ((b - yNeg) - (b - yStar) * e)
        field_simp [hDne]
        linear_combination (b - yStar) * e * hdiff
      rw [← hyStar_eq, hsub_eq, abs_div, abs_of_pos (hD_pos tau htau)]
      have hnum_abs : |r * (b - yStar) * Real.exp (-r * tau)| =
          r * |b - yStar| * Real.exp (-r * tau) := by
        rw [abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos (Real.exp_pos _)]
      rw [hnum_abs]
      have hlo := hD_lower tau htau
      have hgy_pos : 0 < gamma / yStar := div_pos hgamma hyStar_pos
      have hnum_nonneg : 0 ≤ r * |b - yStar| * Real.exp (-r * tau) := by positivity
      calc (r * |b - yStar| * Real.exp (-r * tau)) /
              ((b - yNeg) - (b - yStar) * Real.exp (-r * tau))
          ≤ (r * |b - yStar| * Real.exp (-r * tau)) / (gamma / yStar) :=
            div_le_div_of_nonneg_left hnum_nonneg hgy_pos hlo
        _ = (r * yStar / gamma) * |b - yStar| * Real.exp (-r * tau) := by
            field_simp [ne_of_gt hyStar_pos, ne_of_gt hgamma]
    have htend : Filter.Tendsto (fastPerceptronFlow gamma z b) Filter.atTop (nhds (sigmaGamma gamma z)) := by
      have hexp_zero : Filter.Tendsto (fun tau : ℝ => Real.exp (-r * tau)) Filter.atTop (nhds 0) := by
        have hmul_top : Filter.Tendsto (fun tau : ℝ => r * tau) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hr_pos Filter.tendsto_id
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul_top
        simpa [Function.comp_def, neg_mul] using hcomp
      have hbound_zero : Filter.Tendsto
          (fun tau : ℝ => (r * yStar / gamma) * |b - sigmaGamma gamma z| * Real.exp (-r * tau))
          Filter.atTop (nhds 0) := by
        simpa using hexp_zero.const_mul ((r * yStar / gamma) * |b - sigmaGamma gamma z|)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with tau htau
      simpa [Real.norm_eq_abs] using hflow_bound tau htau
    exact ⟨hflow0, hflow_nonneg, hflow_deriv, hflow_bound, htend⟩

theorem solution_universal_approximation_reduction_and_gronwall :
    StatementUniversalApproximationReductionAndGronwall := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N M f beta alpha omega theta gamma eps X x _ _ hx hres i
    have hxi_pos : 0 < x i := (hx i).1
    have hxi_le : x i ≤ X i := (hx i).2
    have hXi_pos : 0 < X i := lt_of_lt_of_le hxi_pos hxi_le
    set s := ∑ j : Fin M, alpha i j * sigmaGamma gamma ((∑ k : Fin N, omega j k * x k) + theta j)
    have hdiff_eq : reducedVectorField beta alpha omega theta gamma x i - f x i =
        -(x i * ((f x i - beta i) / x i - s)) := by
      unfold reducedVectorField
      dsimp only [s]
      field_simp [ne_of_gt hxi_pos]
      ring
    rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos hxi_pos]
    have h1 : x i * |(f x i - beta i) / x i - s| ≤ x i * (eps / X i) :=
      mul_le_mul_of_nonneg_left (hres i) (le_of_lt hxi_pos)
    have h2 : x i * (eps / X i) ≤ X i * (eps / X i) :=
      mul_le_mul_of_nonneg_right hxi_le (by positivity)
    have h3 : X i * (eps / X i) = eps := mul_div_cancel₀ eps (ne_of_gt hXi_pos)
    linarith
  · intro N f g Kset K T eps xBar xTilde hKpos hTnonneg heps hLip hgf hcontBar hcontTilde
      hderivBar hderivTilde hmem hinit t ht i
    have hcontDiff : ContinuousOn (fun s => xTilde s - xBar s) (Set.Icc 0 T) :=
      hcontTilde.sub hcontBar
    have hderivDiff : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun u => xTilde u - xBar u) (g (xTilde s) - f (xBar s)) (Set.Ici s) s :=
      fun s hs => (hderivTilde s hs).sub (hderivBar s hs)
    have h0 : ‖xTilde 0 - xBar 0‖ ≤ 0 := by
      rw [hinit, sub_self, norm_zero]
    have hbound_deriv : ∀ s ∈ Set.Ico 0 T,
        ‖g (xTilde s) - f (xBar s)‖ ≤ (K : ℝ) * ‖xTilde s - xBar s‖ + eps := by
      intro s hs
      have htri : ‖g (xTilde s) - f (xBar s)‖ ≤
          ‖g (xTilde s) - f (xTilde s)‖ + ‖f (xTilde s) - f (xBar s)‖ := by
        have : g (xTilde s) - f (xBar s) =
            (g (xTilde s) - f (xTilde s)) + (f (xTilde s) - f (xBar s)) := by abel
        rw [this]
        exact norm_add_le _ _
      have hgf_s : ‖g (xTilde s) - f (xTilde s)‖ ≤ eps := by
        rw [pi_norm_le_iff_of_nonneg heps]
        intro j
        simpa [Real.norm_eq_abs] using hgf (xTilde s) (hmem s hs).2 j
      have hlip_s : ‖f (xTilde s) - f (xBar s)‖ ≤ (K : ℝ) * ‖xTilde s - xBar s‖ := by
        have hd := hLip.dist_le_mul (xTilde s) (hmem s hs).2 (xBar s) (hmem s hs).1
        simpa [dist_eq_norm] using hd
      linarith
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      hcontDiff hderivDiff h0 hbound_deriv t ht
    have hcoord : |xTilde t i - xBar t i| ≤ ‖xTilde t - xBar t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (xTilde t - xBar t) i
    have hgb_eq : gronwallBound 0 (K : ℝ) eps (t - 0) =
        (eps / (K : ℝ)) * (Real.exp ((K : ℝ) * t) - 1) := by
      unfold gronwallBound
      rw [if_neg (ne_of_gt hKpos)]
      ring
    have hexp_mono : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hKpos))
    have hle_T : (eps / (K : ℝ)) * (Real.exp ((K : ℝ) * t) - 1) ≤
        ((Real.exp ((K : ℝ) * T) - 1) / (K : ℝ)) * eps := by
      have h1 : (eps / (K : ℝ)) * (Real.exp ((K : ℝ) * t) - 1) ≤
          (eps / (K : ℝ)) * (Real.exp ((K : ℝ) * T) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (eps / (K : ℝ)) * (Real.exp ((K : ℝ) * T) - 1) =
          ((Real.exp ((K : ℝ) * T) - 1) / (K : ℝ)) * eps := by ring
      linarith
    linarith [hcoord, hgron, hgb_eq, hle_T]
  · intro N T c1 c2 eps mu xBar xTilde xFull h1 h2 t ht i
    have htri : |xFull t i - xBar t i| ≤ |xFull t i - xTilde t i| + |xTilde t i - xBar t i| := by
      have : xFull t i - xBar t i = (xFull t i - xTilde t i) + (xTilde t i - xBar t i) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith [h1 t ht i, h2 t ht i]
  · intro N M1 M2 w1 th1 w2 th2 gamma x hgamma
    dsimp only
    constructor
    · intro j1
      exact ⟨sigmaGamma_pos hgamma _, sigmaGamma_root hgamma _⟩
    · intro j2
      exact ⟨sigmaGamma_pos hgamma _, sigmaGamma_root hgamma _⟩

theorem solution_carleman_invariants_and_finite_time_blow_up :
    StatementCarlemanInvariantsAndFiniteTimeBlowUp := by
  refine ⟨?_, ?_, ?_⟩
  · intro x1 z1 z2 z3 z4 z5
    unfold carlemanDx1 carlemanDz1 carlemanDz2 carlemanDz3 carlemanDz4 carlemanDz5
    refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
    intro _ h14 h25
    linear_combination
      (-4 * (z1 - 2) * z2) * h14 + (-2 * (z2 - 2) * (4 + z1 ^ 2)) * h25
  · intro x t hx hxt
    dsimp only
    have hz1_pos : 0 < 2 + Real.sin (x t) := by linarith [Real.neg_one_le_sin (x t)]
    have hz2_pos : 0 < 2 + Real.cos (x t) := by linarith [Real.neg_one_le_cos (x t)]
    have hz1_ne : 2 + Real.sin (x t) ≠ 0 := ne_of_gt hz1_pos
    have hz2_ne : 2 + Real.cos (x t) ≠ 0 := ne_of_gt hz2_pos
    have hdz1 : HasDerivAt (fun s => 2 + Real.sin (x s)) (Real.cos (x t) * Real.sin (x t)) t := by
      have h1 := (Real.hasDerivAt_sin (x t)).comp t hx
      simpa using h1.const_add (2 : ℝ)
    have hdz2 : HasDerivAt (fun s => 2 + Real.cos (x s)) (-(Real.sin (x t)) * Real.sin (x t)) t := by
      have h1 := (Real.hasDerivAt_cos (x t)).comp t hx
      simpa using h1.const_add (2 : ℝ)
    have hdz3 : HasDerivAt (fun s => (x s)⁻¹) (-(Real.sin (x t)) / (x t) ^ 2) t :=
      hx.inv hxt
    have hdz4 : HasDerivAt (fun s => (2 + Real.sin (x s))⁻¹)
        (-(Real.cos (x t) * Real.sin (x t)) / (2 + Real.sin (x t)) ^ 2) t :=
      hdz1.inv hz1_ne
    have hdz5 : HasDerivAt (fun s => (2 + Real.cos (x s))⁻¹)
        (-(-(Real.sin (x t)) * Real.sin (x t)) / (2 + Real.cos (x t)) ^ 2) t :=
      hdz2.inv hz2_ne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hx using 1
      unfold carlemanDx1
      field_simp [hxt]
      ring
    · convert hdz1 using 1
      unfold carlemanDz1
      field_simp [hz1_ne]
      ring
    · convert hdz2 using 1
      unfold carlemanDz2
      field_simp [hz2_ne]
      ring
    · convert hdz3 using 1
      unfold carlemanDz3
      field_simp [hxt]
      ring
    · convert hdz4 using 1
      unfold carlemanDz4
      field_simp [hz1_ne]
      ring
    · convert hdz5 using 1
      unfold carlemanDz5
      field_simp [hz2_ne]
      ring
  · intro a1 delta z50 ha1 hdelta hz50 hblow
    set tStar := carlemanBlowUpTime delta z50
    set x1 : ℝ → ℝ := fun t => a1 + (delta / 2) * (1 - Real.exp (-2 * t))
    set z1 : ℝ → ℝ := fun t => 2 + delta * Real.exp (-2 * t)
    set z2 : ℝ → ℝ := fun t => 1 / z50 - (delta ^ 2 / 4) * (1 - Real.exp (-4 * t))
    set z3 : ℝ → ℝ := fun t => (x1 t)⁻¹
    set z4 : ℝ → ℝ := fun _ => (1 / 2 : ℝ)
    set z5 : ℝ → ℝ := fun t => (z2 t)⁻¹
    have harg_pos : 0 < 1 - 4 / (delta ^ 2 * z50) := by
      have hdiv : 4 / (delta ^ 2 * z50) < 1 := by
        rw [div_lt_one (by positivity)]
        exact hblow
      linarith
    have harg_lt : 1 - 4 / (delta ^ 2 * z50) < 1 := by
      have hdiv_pos : 0 < 4 / (delta ^ 2 * z50) := by positivity
      linarith
    have htStar_pos : 0 < tStar := by
      dsimp only [tStar, carlemanBlowUpTime]
      have hlog : Real.log (1 - 4 / (delta ^ 2 * z50)) < 0 := Real.log_neg harg_pos harg_lt
      linarith
    have hexp_tStar : Real.exp (-4 * tStar) = 1 - 4 / (delta ^ 2 * z50) := by
      have heq : -4 * tStar = Real.log (1 - 4 / (delta ^ 2 * z50)) := by
        dsimp only [tStar, carlemanBlowUpTime]; ring
      rw [heq, Real.exp_log harg_pos]
    have hz2_tStar : z2 tStar = 0 := by
      dsimp only [z2]
      rw [hexp_tStar]
      field_simp [ne_of_gt hdelta, ne_of_gt hz50]
      ring
    have hz2_pos_lt : ∀ t : ℝ, t < tStar → 0 < z2 t := by
      intro t ht
      have hexp_gt : Real.exp (-4 * tStar) < Real.exp (-4 * t) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hrew : z2 t = z2 t - z2 tStar := by rw [hz2_tStar, sub_zero]
      rw [hrew]
      dsimp only [z2]
      have hdiff : (1 / z50 - delta ^ 2 / 4 * (1 - Real.exp (-4 * t))) -
          (1 / z50 - delta ^ 2 / 4 * (1 - Real.exp (-4 * tStar))) =
          (delta ^ 2 / 4) * (Real.exp (-4 * t) - Real.exp (-4 * tStar)) := by ring
      rw [hdiff]
      positivity
    refine ⟨htStar_pos, ?_, ?_⟩
    · intro t ht0 htlt
      have hexp2_le : Real.exp (-2 * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      have hx1_pos : 0 < x1 t := by
        dsimp only [x1]; nlinarith
      have hz1_pos : 0 < z1 t := by
        dsimp only [z1]; positivity
      have hz2_pos : 0 < z2 t := hz2_pos_lt t htlt
      have hz3_pos : 0 < z3 t := inv_pos.mpr hx1_pos
      have hz4_pos : 0 < z4 t := by dsimp only [z4]; norm_num
      have hz5_pos : 0 < z5 t := inv_pos.mpr hz2_pos
      have hexp2_d : HasDerivAt (fun s => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
        have hlin : HasDerivAt (fun s => -2 * s) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        simpa [mul_comm] using hlin.exp
      have hexp4_d : HasDerivAt (fun s => Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t := by
        have hlin : HasDerivAt (fun s => -4 * s) (-4) t := by
          simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
        simpa [mul_comm] using hlin.exp
      have hdx1 : HasDerivAt x1 (delta * Real.exp (-2 * t)) t := by
        dsimp only [x1]
        refine (((hexp2_d.const_sub (1 : ℝ)).const_mul (delta / 2)).const_add a1).congr_deriv ?_
        ring
      have hdz1 : HasDerivAt z1 (-2 * delta * Real.exp (-2 * t)) t := by
        dsimp only [z1]
        refine ((hexp2_d.const_mul delta).const_add (2 : ℝ)).congr_deriv ?_
        ring
      have hdz2 : HasDerivAt z2 (-(delta ^ 2) * Real.exp (-4 * t)) t := by
        dsimp only [z2]
        refine (((hexp4_d.const_sub (1 : ℝ)).const_mul (delta ^ 2 / 4)).const_sub (1 / z50)).congr_deriv ?_
        ring
      have hdz3 : HasDerivAt z3 (-(delta * Real.exp (-2 * t)) / (x1 t) ^ 2) t :=
        hdx1.inv (ne_of_gt hx1_pos)
      have hdz4 : HasDerivAt z4 0 t := hasDerivAt_const t (1 / 2 : ℝ)
      have hdz5 : HasDerivAt z5 (-(-(delta ^ 2) * Real.exp (-4 * t)) / (z2 t) ^ 2) t :=
        hdz2.inv (ne_of_gt hz2_pos)
      have hexp4_sq : Real.exp (-(4 * t)) = Real.exp (-(2 * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      refine ⟨hx1_pos, hz1_pos, hz2_pos, hz3_pos, hz4_pos, hz5_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine hdx1.congr_deriv ?_
        unfold carlemanDx1
        dsimp only [z1, z3]
        field_simp [ne_of_gt hx1_pos]
        ring
      · refine hdz1.congr_deriv ?_
        unfold carlemanDz1
        dsimp only [z1, z4]
        ring
      · refine hdz2.congr_deriv ?_
        unfold carlemanDz2
        dsimp only [z1, z5]
        field_simp [ne_of_gt hz2_pos]
        rw [hexp4_sq]
        ring
      · refine hdz3.congr_deriv ?_
        unfold carlemanDz3
        dsimp only [z1, z3]
        field_simp [ne_of_gt hx1_pos]
        ring
      · refine hdz4.congr_deriv ?_
        unfold carlemanDz4
        dsimp only [z4]
        ring
      · refine hdz5.congr_deriv ?_
        unfold carlemanDz5
        dsimp only [z1, z5]
        field_simp [ne_of_gt hz2_pos]
        rw [hexp4_sq]
        ring
    · have hz2_cont : Continuous z2 := by
        dsimp only [z2]
        continuity
      have hz2_tend_zero : Filter.Tendsto z2 (nhdsWithin tStar (Set.Iio tStar)) (nhds 0) := by
        rw [← hz2_tStar]
        exact (hz2_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hz2_tend_gt : Filter.Tendsto z2 (nhdsWithin tStar (Set.Iio tStar))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hz2_tend_zero, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hz2_pos_lt t ht
      exact hz2_tend_gt.inv_tendsto_nhdsGT_zero

private lemma sigmaGamma_one_lt_iff {z u : ℝ} (hu : 0 < u) :
    sigmaGamma 1 z < u ↔ 0 < u ^ 2 - z * u - 1 := by
  have hfac := perceptronRHS_factor (by norm_num : (0 : ℝ) < 1) z u
  unfold perceptronRHS at hfac
  have hsum_pos : 0 < u + sigmaGamma 1 (-z) := by
    have := sigmaGamma_pos (by norm_num : (0 : ℝ) < 1) (-z)
    linarith
  have heq : u ^ 2 - z * u - 1 = (u - sigmaGamma 1 z) * (u + sigmaGamma 1 (-z)) := by linarith
  rw [heq]
  constructor
  · intro hlt
    exact mul_pos (by linarith) hsum_pos
  · intro hpos
    by_contra hge
    push Not at hge
    nlinarith

private lemma lt_sigmaGamma_one_iff {z l : ℝ} (hl : 0 ≤ l) :
    l < sigmaGamma 1 z ↔ l ^ 2 - z * l - 1 < 0 := by
  have hfac := perceptronRHS_factor (by norm_num : (0 : ℝ) < 1) z l
  unfold perceptronRHS at hfac
  have hsum_pos : 0 < l + sigmaGamma 1 (-z) := by
    have := sigmaGamma_pos (by norm_num : (0 : ℝ) < 1) (-z)
    linarith
  have heq : l ^ 2 - z * l - 1 = (l - sigmaGamma 1 z) * (l + sigmaGamma 1 (-z)) := by linarith
  rw [heq]
  constructor
  · intro hlt
    nlinarith
  · intro hneg
    by_contra hge
    push Not at hge
    nlinarith

theorem solution_dna_implementation_and_published_errata_audit :
    StatementDNAImplementationAndPublishedErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro kappa sig mu gamma th om x y tau hkappa hsig hmu hy
    dsimp only
    have hlin : HasDerivAt (fun s : ℝ => s / kappa) (1 / kappa) tau := by
      simpa using (hasDerivAt_id tau).div_const kappa
    have hcomp := (hy.comp tau hlin).const_mul sig
    refine hcomp.congr_deriv ?_
    field_simp [ne_of_gt hkappa, ne_of_gt hsig, ne_of_gt hmu]
  · intro gBuf k0 delta hg hk0 hdelta
    dsimp only
    have hgne : gBuf ≠ 0 := by linarith
    have hdne : delta ≠ 0 := ne_of_gt hdelta
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hgne, hdne]
    · intro hEq
      have h1 : gBuf * k0 = k0 := by
        calc gBuf * k0 = gBuf * (k0 / delta) * (gBuf * delta) / gBuf := by
              field_simp [hgne, hdne]
          _ = k0 := hEq
      nlinarith
    · field_simp [hgne, hdne]
    · field_simp [hgne, hdne]
  · intro j
    fin_cases j <;>
    · unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB
      norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB; norm_num
    · unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB; norm_num
    · unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB; norm_num
    · unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB; norm_num
    · unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB; norm_num
    · unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB; norm_num
    · rw [lt_sigmaGamma_one_iff (by norm_num), sigmaGamma_one_lt_iff (by norm_num)]
      unfold oscW1 oscW2 oscTheta; norm_num
    · rw [lt_sigmaGamma_one_iff (by norm_num), sigmaGamma_one_lt_iff (by norm_num)]
      unfold oscW1 oscW2 oscTheta; norm_num
    · rw [lt_sigmaGamma_one_iff (by norm_num), sigmaGamma_one_lt_iff (by norm_num)]
      unfold oscW1 oscW2 oscTheta; norm_num
    · rw [lt_sigmaGamma_one_iff (by norm_num), sigmaGamma_one_lt_iff (by norm_num)]
      unfold oscW1 oscW2 oscTheta; norm_num
    · rw [lt_sigmaGamma_one_iff (by norm_num), sigmaGamma_one_lt_iff (by norm_num)]
      unfold oscW1 oscW2 oscTheta; norm_num
    · rw [lt_sigmaGamma_one_iff (by norm_num), sigmaGamma_one_lt_iff (by norm_num)]
      unfold oscW1 oscW2 oscTheta; norm_num
  · rintro ⟨x1, x2, h0, h1, h2⟩
    unfold perceptronRHS oscW1 oscW2 oscTheta printedOscB at h0 h1 h2
    linarith

end BioProblems.RecurrentNeuralCRNApproximation
