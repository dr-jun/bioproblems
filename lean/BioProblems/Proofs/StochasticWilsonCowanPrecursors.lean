import BioProblems.Statements.StochasticWilsonCowanPrecursors

/-!
# Verified Proofs: Stochastic 1-D Wilson-Cowan Neural Field

Machine-verified Lean 4.33.1 + Mathlib proofs of all six target theorems in
`BioProblems.Statements.StochasticWilsonCowanPrecursors` for Negahbani et al. (2015),
*Journal of Mathematical Neuroscience* 5:9 (DOI `10.1186/s13408-015-0021-x`).
-/

namespace BioProblems.Proofs.StochasticWilsonCowanPrecursors

open BioProblems.Statements.StochasticWilsonCowanPrecursors

private lemma lorentzK_zero (Λ : ℝ) (hΛ : 0 < Λ) : lorentzK Λ 0 = 1 := by
  unfold lorentzK
  have hne : Λ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hΛ)
  simp [hne]

private lemma sigmoid_pos_lt (Smax a θ v : ℝ) (hS : 0 < Smax) :
    0 < sigmoid Smax a θ v ∧ sigmoid Smax a θ v < Smax := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-a * (v - θ)) := Real.exp_pos _
  have hden : 1 < 1 + Real.exp (-a * (v - θ)) := by linarith
  have hden_pos : 0 < 1 + Real.exp (-a * (v - θ)) := by linarith
  refine ⟨div_pos hS hden_pos, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  nlinarith

private lemma sigmoid_hasDerivAt (Smax a θ v : ℝ) (hS : 0 < Smax) :
    HasDerivAt (sigmoid Smax a θ) (sigmoidDeriv Smax a θ v) v := by
  unfold sigmoid sigmoidDeriv
  have hlin : HasDerivAt (fun x : ℝ => -a * (x - θ)) (-a * 1) v :=
    ((hasDerivAt_id v).sub_const θ).const_mul (-a)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-a * (x - θ)))
      (Real.exp (-a * (v - θ)) * (-a * 1)) v := hlin.exp
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-a * (x - θ)))
      (0 + Real.exp (-a * (v - θ)) * (-a * 1)) v := (hasDerivAt_const v (1 : ℝ)).add hexp
  have hden_ne : 1 + Real.exp (-a * (v - θ)) ≠ 0 := by linarith [Real.exp_pos (-a * (v - θ))]
  have hdiv : HasDerivAt (fun x : ℝ => Smax / (1 + Real.exp (-a * (x - θ))))
      ((0 * (1 + Real.exp (-a * (v - θ))) - Smax * (0 + Real.exp (-a * (v - θ)) * (-a * 1))) /
        (1 + Real.exp (-a * (v - θ))) ^ 2) v :=
    (hasDerivAt_const v Smax).div hden hden_ne
  have hS_ne : Smax ≠ 0 := ne_of_gt hS
  refine hdiv.congr_deriv ?_
  unfold sigmoid
  field_simp [hS_ne, hden_ne]
  ring

private lemma fourier_cos_exp_integral (Λ q : ℝ) (hΛ : 0 < Λ) :
    (∫ x in Set.Ioi (0 : ℝ), Λ * Real.exp (-Λ * x) * Real.cos (q * x)) = lorentzK Λ q := by
  have hden_pos : 0 < Λ ^ 2 + q ^ 2 := by nlinarith
  have hden_ne : Λ ^ 2 + q ^ 2 ≠ 0 := ne_of_gt hden_pos
  let F : ℝ → ℝ := fun x =>
    (Λ / (Λ ^ 2 + q ^ 2)) * Real.exp (-Λ * x) * (-Λ * Real.cos (q * x) + q * Real.sin (q * x))
  let f : ℝ → ℝ := fun x => Λ * Real.exp (-Λ * x) * Real.cos (q * x)
  have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f x) x := by
    intro x _
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-Λ * t)) (Real.exp (-Λ * x) * (-Λ * 1)) x :=
      ((hasDerivAt_id x).const_mul (-Λ)).exp
    have hq : HasDerivAt (fun t : ℝ => q * t) (q * 1) x := (hasDerivAt_id x).const_mul q
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (q * t)) (-Real.sin (q * x) * (q * 1)) x :=
      hq.cos
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (q * t)) (Real.cos (q * x) * (q * 1)) x :=
      hq.sin
    have htrig : HasDerivAt (fun t : ℝ => -Λ * Real.cos (q * t) + q * Real.sin (q * t))
        (-Λ * (-Real.sin (q * x) * (q * 1)) + q * (Real.cos (q * x) * (q * 1))) x :=
      (hcos.const_mul (-Λ)).add (hsin.const_mul q)
    have hprod : HasDerivAt F
        (Λ / (Λ ^ 2 + q ^ 2) * (Real.exp (-Λ * x) * (-Λ * 1)) *
            (-Λ * Real.cos (q * x) + q * Real.sin (q * x)) +
          Λ / (Λ ^ 2 + q ^ 2) * Real.exp (-Λ * x) *
            (-Λ * (-Real.sin (q * x) * (q * 1)) + q * (Real.cos (q * x) * (q * 1)))) x :=
      (hexp.const_mul (Λ / (Λ ^ 2 + q ^ 2))).mul htrig
    refine hprod.congr_deriv ?_
    dsimp only [f]
    field_simp [hden_ne]
    ring
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hcont : Continuous F := by fun_prop
    exact hcont.continuousWithinAt
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hexp_zero : Filter.Tendsto (fun x : ℝ => Real.exp (-Λ * x)) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun x : ℝ => -Λ * x) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp hneg
    have hbound_zero : Filter.Tendsto
        (fun x : ℝ => ((Λ / (Λ ^ 2 + q ^ 2)) * (Λ + |q|)) * Real.exp (-Λ * x))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hexp_zero.const_mul ((Λ / (Λ ^ 2 + q ^ 2)) * (Λ + |q|))
    have hneg_zero : Filter.Tendsto
        (fun x : ℝ => -(((Λ / (Λ ^ 2 + q ^ 2)) * (Λ + |q|)) * Real.exp (-Λ * x)))
        Filter.atTop (nhds 0) := by
      simpa [neg_zero] using hbound_zero.neg
    have habs_le : ∀ x : ℝ, |F x| ≤ ((Λ / (Λ ^ 2 + q ^ 2)) * (Λ + |q|)) * Real.exp (-Λ * x) := by
      intro x
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (le_of_lt hΛ) (le_of_lt hden_pos)),
        abs_of_pos (Real.exp_pos _)]
      have htri : |-Λ * Real.cos (q * x) + q * Real.sin (q * x)| ≤ Λ + |q| := by
        calc |-Λ * Real.cos (q * x) + q * Real.sin (q * x)|
            ≤ |-Λ * Real.cos (q * x)| + |q * Real.sin (q * x)| := abs_add_le _ _
          _ = Λ * |Real.cos (q * x)| + |q| * |Real.sin (q * x)| := by
              rw [abs_mul, abs_neg, abs_of_pos hΛ, abs_mul]
          _ ≤ Λ * 1 + |q| * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = Λ + |q| := by ring
      have h1 : Λ / (Λ ^ 2 + q ^ 2) * Real.exp (-Λ * x) *
          |-Λ * Real.cos (q * x) + q * Real.sin (q * x)| ≤
          Λ / (Λ ^ 2 + q ^ 2) * Real.exp (-Λ * x) * (Λ + |q|) :=
        mul_le_mul_of_nonneg_left htri
          (mul_nonneg (div_nonneg (le_of_lt hΛ) (le_of_lt hden_pos)) (le_of_lt (Real.exp_pos _)))
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_zero hbound_zero
      (fun x => by linarith [(abs_le.mp (habs_le x)).1])
      (fun x => (abs_le.mp (habs_le x)).2)
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => Λ * Real.exp (-Λ * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -Λ < 0) 0).const_mul Λ
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hΛ, abs_of_pos (Real.exp_pos _)]
    have h1 : Λ * Real.exp (-Λ * x) * |Real.cos (q * x)| ≤ Λ * Real.exp (-Λ * x) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (mul_nonneg (le_of_lt hΛ) (le_of_lt (Real.exp_pos _)))
    linarith
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hf_int hF_tendsto
  have hF0 : F 0 = -(lorentzK Λ q) := by
    dsimp only [F]; unfold lorentzK
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
    field_simp [hden_ne]
    ring
  rw [hint, hF0]
  ring

theorem solution_sigmoid_and_kernel_fourier_transfer :
    TargetSigmoidAndKernelFourierTransfer := by
  refine ⟨?_, ?_⟩
  · intro Smax a θ hS ha
    refine ⟨?_, fun v => sigmoid_pos_lt Smax a θ v hS, fun v => sigmoid_hasDerivAt Smax a θ v hS,
      ?_, ?_, ?_, ?_⟩
    · unfold sigmoid; simp; ring
    · intro v
      unfold sigmoidDeriv
      rcases sigmoid_pos_lt Smax a θ v hS with ⟨hpos, hlt⟩
      have h1 : 0 < 1 - sigmoid Smax a θ v / Smax := by
        rw [sub_pos, div_lt_one hS]; exact hlt
      exact mul_pos (mul_pos ha hpos) h1
    · unfold sigmoidDeriv sigmoid
      simp only [sub_self, mul_zero, Real.exp_zero]
      have hS_ne : Smax ≠ 0 := ne_of_gt hS
      field_simp [hS_ne]
      ring
    · intro v
      unfold sigmoidDeriv
      set s := sigmoid Smax a θ v
      have hS_ne : Smax ≠ 0 := ne_of_gt hS
      have hdiff : a * Smax / 4 - a * s * (1 - s / Smax) = a / Smax * (s - Smax / 2) ^ 2 := by
        field_simp [hS_ne]; ring
      have hnn : 0 ≤ a / Smax * (s - Smax / 2) ^ 2 :=
        mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hS)) (sq_nonneg _)
      linarith
    · intro v
      unfold sigmoidDeriv
      set s := sigmoid Smax a θ v
      have hS_ne : Smax ≠ 0 := ne_of_gt hS
      have hdiff : a * Smax / 4 - a * s * (1 - s / Smax) = a / Smax * (s - Smax / 2) ^ 2 := by
        field_simp [hS_ne]; ring
      constructor
      · intro heq
        have hzero : a / Smax * (s - Smax / 2) ^ 2 = 0 := by linarith
        have hpos_coef : a / Smax ≠ 0 := ne_of_gt (div_pos ha hS)
        have hsq0 : (s - Smax / 2) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hpos_coef
        have hs : s = Smax / 2 := by nlinarith
        dsimp only [s] at hs
        unfold sigmoid at hs
        have hden_ne : 1 + Real.exp (-a * (v - θ)) ≠ 0 := by linarith [Real.exp_pos (-a * (v - θ))]
        have hexp1 : Real.exp (-a * (v - θ)) = 1 := by
          have hmul : Smax * 2 = Smax * (1 + Real.exp (-a * (v - θ))) := by
            rw [div_eq_div_iff hden_ne (by norm_num)] at hs
            exact hs
          nlinarith
        have harg : -a * (v - θ) = 0 := Real.exp_injective (by simpa [Real.exp_zero] using hexp1)
        have hsub : v - θ = 0 := (mul_eq_zero.mp harg).resolve_left (by linarith)
        linarith
      · intro hv
        subst hv
        dsimp only [s]
        unfold sigmoid
        simp only [sub_self, mul_zero, Real.exp_zero]
        field_simp [hS_ne]
        ring
  · intro Λ q hΛ
    have hΛ2 : 0 < Λ ^ 2 := sq_pos_of_pos hΛ
    have hden_pos : 0 < Λ ^ 2 + q ^ 2 := by nlinarith
    refine ⟨fourier_cos_exp_integral Λ q hΛ, ?_, ?_, ?_, lorentzK_zero Λ hΛ, ?_, ?_, ?_⟩
    · have h0 := fourier_cos_exp_integral Λ 0 hΛ
      simp only [zero_mul, Real.cos_zero, mul_one] at h0
      rw [h0, lorentzK_zero Λ hΛ]
    · unfold lorentzK
      exact div_pos hΛ2 hden_pos
    · unfold lorentzK
      rw [div_le_one hden_pos]
      nlinarith
    · unfold lorentzK; ring
    · intro q₁ q₂ hlt
      unfold lorentzK
      have hd1 : 0 < Λ ^ 2 + q₁ ^ 2 := by nlinarith
      have hd2 : 0 < Λ ^ 2 + q₂ ^ 2 := by nlinarith
      rw [div_lt_div_iff₀ hd2 hd1]
      nlinarith
    · intro Λ₂ hle
      unfold lorentzK
      have hΛ₂_pos : 0 < Λ₂ := lt_of_lt_of_le hΛ hle
      have hd1 : 0 < Λ ^ 2 + q ^ 2 := by nlinarith
      have hd2 : 0 < Λ₂ ^ 2 + q ^ 2 := by nlinarith
      rw [div_le_div_iff₀ hd1 hd2]
      have hsq : Λ ^ 2 ≤ Λ₂ ^ 2 := by nlinarith
      nlinarith [sq_nonneg q]

private lemma log_five_bounds : (3 / 2 : ℝ) < Real.log 5 ∧ Real.log 5 < 9 / 5 := by
  constructor
  · have h1 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have hneg := Real.add_one_le_exp (-(1 / 8 : ℝ))
      have hmul : Real.exp (-(1 / 8 : ℝ)) * Real.exp (1 / 8 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
      nlinarith
    have hpow : (Real.exp (1 / 8 : ℝ)) ^ 12 ≤ (8 / 7 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 12
    have hexp12 : (Real.exp (1 / 8 : ℝ)) ^ 12 = Real.exp (3 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hnum : ((8 / 7 : ℝ) ^ 12) < 5 := by norm_num
    have hlt : Real.exp (3 / 2 : ℝ) < Real.exp (Real.log 5) := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      linarith
    exact Real.exp_lt_exp.mp hlt
  · have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
      have h := Real.add_one_le_exp (1 / 5 : ℝ)
      linarith
    have hpow : (6 / 5 : ℝ) ^ 9 ≤ (Real.exp (1 / 5 : ℝ)) ^ 9 :=
      pow_le_pow_left₀ (by norm_num) h1 9
    have hexp9 : (Real.exp (1 / 5 : ℝ)) ^ 9 = Real.exp (9 / 5 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hnum : (5 : ℝ) < (6 / 5 : ℝ) ^ 9 := by norm_num
    have hlt : Real.exp (Real.log 5) < Real.exp (9 / 5 : ℝ) := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      linarith
    exact Real.exp_lt_exp.mp hlt

theorem solution_homogeneous_bifurcations_and_table1_audit :
    TargetHomogeneousBifurcationsAndTable1Audit := by
  refine ⟨?_, ?_, ?_⟩
  · intro τE τI SmaxE aE θE SmaxI aI θI bEE bIE bEI Q E hτE hτI hSE haE hSI _haI hE0 hElt
    dsimp only
    set SEp := aE * E * (1 - E / SmaxE)
    have hSEp_pos : 0 < SEp := by
      have h1 : 0 < 1 - E / SmaxE := by rw [sub_pos, div_lt_one hSE]; exact hElt
      exact mul_pos (mul_pos haE hE0) h1
    have hSEp_ne : SEp ≠ 0 := ne_of_gt hSEp_pos
    have hτE_ne : τE ≠ 0 := ne_of_gt hτE
    have hτI_ne : τI ≠ 0 := ne_of_gt hτI
    have hE_ne : E ≠ 0 := ne_of_gt hE0
    have hSE_ne : SmaxE ≠ 0 := ne_of_gt hSE
    have harg_pos : 0 < SmaxE / E - 1 := by rw [sub_pos, one_lt_div hE0]; exact hElt
    have harg_ne : SmaxE / E - 1 ≠ 0 := ne_of_gt harg_pos
    constructor
    · unfold nullclineP
      have hdiv : HasDerivAt (fun x : ℝ => SmaxE / x) (-(SmaxE) / E ^ 2) E := by
        have h : HasDerivAt (fun x : ℝ => SmaxE / x) ((0 * E - SmaxE * 1) / E ^ 2) E :=
          (hasDerivAt_const E SmaxE).div (hasDerivAt_id E) hE_ne
        exact h.congr_deriv (by ring)
      have hsub1 : HasDerivAt (fun x : ℝ => SmaxE / x - 1) (-(SmaxE) / E ^ 2) E :=
        hdiv.sub_const 1
      have hlog : HasDerivAt (fun x : ℝ => Real.log (SmaxE / x - 1))
          ((-(SmaxE) / E ^ 2) / (SmaxE / E - 1)) E := hsub1.log harg_ne
      have hterm1 : HasDerivAt (fun x : ℝ => θE - (1 / aE) * Real.log (SmaxE / x - 1))
          (0 - (1 / aE) * ((-(SmaxE) / E ^ 2) / (SmaxE / E - 1))) E :=
        (hasDerivAt_const E θE).sub (hlog.const_mul (1 / aE))
      have hterm2 : HasDerivAt (fun x : ℝ => bEE * x) (bEE * 1) E :=
        (hasDerivAt_id E).const_mul bEE
      have hlinI : HasDerivAt (fun x : ℝ => bEI * x + Q) (bEI * 1) E :=
        ((hasDerivAt_id E).const_mul bEI).add_const Q
      have hsigI : HasDerivAt (sigmoid SmaxI aI θI ∘ fun x : ℝ => bEI * x + Q)
          (sigmoidDeriv SmaxI aI θI (bEI * E + Q) * (bEI * 1)) E :=
        (sigmoid_hasDerivAt SmaxI aI θI (bEI * E + Q) hSI).comp E hlinI
      have hfull : HasDerivAt
          (fun x : ℝ => θE - (1 / aE) * Real.log (SmaxE / x - 1) - bEE * x +
            bIE * sigmoid SmaxI aI θI (bEI * x + Q))
          (0 - (1 / aE) * ((-(SmaxE) / E ^ 2) / (SmaxE / E - 1)) - bEE * 1 +
            bIE * (sigmoidDeriv SmaxI aI θI (bEI * E + Q) * (bEI * 1))) E :=
        (hterm1.sub hterm2).add (hsigI.const_mul bIE)
      refine hfull.congr_deriv ?_
      unfold wcDet
      rw [lorentzK_zero 1 one_pos]
      have haE_ne : aE ≠ 0 := ne_of_gt haE
      have hsubE_ne : SmaxE - E ≠ 0 := by linarith
      have h1sub_ne : 1 - E / SmaxE ≠ 0 := by
        intro h; apply hsubE_ne; field_simp [hSE_ne] at h; linarith
      dsimp only [SEp]
      field_simp [hτE_ne, hτI_ne, haE_ne, hE_ne, hSE_ne, harg_ne, h1sub_ne]
      ring
    · constructor
      · intro h
        have hmul : τE * τI * wcDet τE τI bEE bIE bEI 0 1 1 1 1 SEp
            (sigmoidDeriv SmaxI aI θI (bEI * E + Q)) 0 = 0 :=
          (div_eq_zero_iff.mp h).resolve_right hSEp_ne
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (mul_pos hτE hτI))
      · intro h; rw [h]; simp
  · intro E
    dsimp only
    unfold wcTrace
    rw [lorentzK_zero 1 one_pos]
    constructor
    · intro h
      have hfac : (12 * E - 1) * (60 * E - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num
  · dsimp only
    have hIHB : sigmoid (3 / 20) 9 (11 / 5) (10 * (1 / 12 : ℝ) + 27 / 20) =
        (3 / 20) / (1 + Real.exp (3 / 20)) := by
      unfold sigmoid
      congr 2; congr 1; norm_num
    have hP10 : nullclineP (1 / 10) 9 (11 / 5) (3 / 20) 9 (11 / 5) 18 10 10 (27 / 20) (1 / 12) =
        7 / 10 + (1 / 9) * Real.log 5 +
          10 * sigmoid (3 / 20) 9 (11 / 5) (10 * (1 / 12 : ℝ) + 27 / 20) := by
      unfold nullclineP
      have harg : (1 / 10 : ℝ) / (1 / 12) - 1 = (5 : ℝ)⁻¹ := by norm_num
      rw [harg, Real.log_inv]
      ring
    have hP19 : nullclineP (1 / 10) 9 (11 / 5) (3 / 20) 9 (11 / 5) 18 19 10 (27 / 20) (1 / 12) =
        7 / 10 + (1 / 9) * Real.log 5 +
          19 * sigmoid (3 / 20) 9 (11 / 5) (10 * (1 / 12 : ℝ) + 27 / 20) := by
      unfold nullclineP
      have harg : (1 / 10 : ℝ) / (1 / 12) - 1 = (5 : ℝ)⁻¹ := by norm_num
      rw [harg, Real.log_inv]
      ring
    have hexp_lo : (23 / 20 : ℝ) ≤ Real.exp (3 / 20 : ℝ) := by
      have h := Real.add_one_le_exp (3 / 20 : ℝ)
      linarith
    have hexp_hi : Real.exp (3 / 20 : ℝ) ≤ 20 / 17 := by
      have hneg := Real.add_one_le_exp (-(3 / 20 : ℝ))
      have hmul : Real.exp (-(3 / 20 : ℝ)) * Real.exp (3 / 20 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (3 / 20 : ℝ) := Real.exp_pos _
      nlinarith
    have hI_lo : (51 / 740 : ℝ) ≤ (3 / 20) / (1 + Real.exp (3 / 20 : ℝ)) := by
      have hden : 0 < 1 + Real.exp (3 / 20 : ℝ) := by linarith [Real.exp_pos (3 / 20 : ℝ)]
      rw [le_div_iff₀ hden]; linarith
    have hI_hi : (3 / 20 : ℝ) / (1 + Real.exp (3 / 20 : ℝ)) ≤ 3 / 43 := by
      have hden : 0 < 1 + Real.exp (3 / 20 : ℝ) := by linarith [Real.exp_pos (3 / 20 : ℝ)]
      rw [div_le_iff₀ hden]; linarith
    rcases log_five_bounds with ⟨hlog_lo, hlog_hi⟩
    refine ⟨hIHB, hP10, hP19, by linarith, ?_, ?_, ?_⟩
    · rw [hP10, hIHB]; linarith
    · rw [hP19, hIHB]; linarith
    · rw [hP19, hIHB]; linarith

theorem solution_stationary_turing_criterion :
    TargetStationaryTuringCriterion := by
  refine ⟨?_, ?_, ?_⟩
  · intro τE τI bEE bIE bEI ΛEE ΛIE ΛEI ΛII SEp SIp q hτE hτI hbEE hbIE hbEI
      hΛEE hΛIE hΛEI _hΛII hSEp hSIp hle1
    unfold wcDet lorentzK
    apply div_pos _ (mul_pos hτE hτI)
    have hKEE_le : ΛEE ^ 2 / (ΛEE ^ 2 + q ^ 2) ≤ 1 := by
      rw [div_le_one (by nlinarith)]; nlinarith
    have hKIE_pos : 0 < ΛIE ^ 2 / (ΛIE ^ 2 + q ^ 2) := div_pos (sq_pos_of_pos hΛIE) (by nlinarith)
    have hKEI_pos : 0 < ΛEI ^ 2 / (ΛEI ^ 2 + q ^ 2) := div_pos (sq_pos_of_pos hΛEI) (by nlinarith)
    have hprod_pos : 0 < SEp * bIE * (ΛIE ^ 2 / (ΛIE ^ 2 + q ^ 2)) *
        (SIp * bEI * (ΛEI ^ 2 / (ΛEI ^ 2 + q ^ 2))) :=
      mul_pos (mul_pos (mul_pos hSEp hbIE) hKIE_pos) (mul_pos (mul_pos hSIp hbEI) hKEI_pos)
    have h1 : SEp * bEE * (ΛEE ^ 2 / (ΛEE ^ 2 + q ^ 2)) ≤ SEp * bEE :=
      mul_le_of_le_one_right (mul_nonneg (le_of_lt hSEp) hbEE) hKEE_le
    nlinarith
  · intro τE τI bEE bIE bEI Λ SEp SIp hτE hτI hbEE hbIE hbEI hΛ hSEp hSIp
    dsimp only
    set gEE := SEp * bEE
    set G := SEp * SIp * bIE * bEI
    have hgEE_pos : 0 < gEE := mul_pos hSEp hbEE
    have hG_pos : 0 < G := mul_pos (mul_pos (mul_pos hSEp hSIp) hbIE) hbEI
    have hτ_pos : 0 < τE * τI := mul_pos hτE hτI
    have hdet_eq : ∀ q : ℝ,
        wcDet τE τI bEE bIE bEI 0 Λ Λ Λ Λ SEp SIp q =
          (1 - gEE * lorentzK Λ q + G * (lorentzK Λ q) ^ 2) / (τE * τI) := by
      intro q
      unfold wcDet
      dsimp only [gEE, G]
      ring
    have hK0 : lorentzK Λ 0 = 1 := lorentzK_zero Λ hΛ
    constructor
    · rintro ⟨hdet0, q, hq_ne, hdetq⟩
      rw [hdet_eq 0, hK0] at hdet0
      rw [div_pos_iff_of_pos_right hτ_pos] at hdet0
      rw [hdet_eq q, div_neg_iff] at hdetq
      have hpoly_neg : 1 - gEE * lorentzK Λ q + G * (lorentzK Λ q) ^ 2 < 0 := by
        rcases hdetq with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · exact h1
      set x := lorentzK Λ q
      have hx_pos : 0 < x := div_pos (sq_pos_of_pos hΛ) (by nlinarith)
      have hx_lt1 : x < 1 := by
        unfold x lorentzK
        rw [div_lt_one (by nlinarith)]
        have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
        linarith
      have hG_gt : gEE - 1 < G := by linarith
      have hdisc : G < gEE ^ 2 / 4 := by
        have hsq : 0 ≤ (2 * G * x - gEE) ^ 2 := sq_nonneg _
        nlinarith
      have hgEE_gt2 : 2 < gEE := by
        have h1 : (1 - x) * (1 - (gEE - 1) * x) < 0 := by nlinarith
        have h2 : 1 - (gEE - 1) * x < 0 := by nlinarith
        nlinarith
      exact ⟨hgEE_gt2, hG_gt, hdisc⟩
    · rintro ⟨hgEE_gt2, hG_gt, hG_lt⟩
      constructor
      · rw [hdet_eq 0, hK0]
        apply div_pos _ hτ_pos
        linarith
      · set xstar := gEE / (2 * G)
        have hx_pos : 0 < xstar := div_pos hgEE_pos (by linarith)
        have hx_lt1 : xstar < 1 := by
          dsimp only [xstar]
          rw [div_lt_one (by linarith)]
          linarith
        have hq2_pos : 0 < Λ ^ 2 * (1 / xstar - 1) := by
          have h1 : 1 < 1 / xstar := by rw [one_lt_div hx_pos]; exact hx_lt1
          exact mul_pos (sq_pos_of_pos hΛ) (by linarith)
        refine ⟨Real.sqrt (Λ ^ 2 * (1 / xstar - 1)), ne_of_gt (Real.sqrt_pos.mpr hq2_pos), ?_⟩
        rw [hdet_eq]
        have hKstar : lorentzK Λ (Real.sqrt (Λ ^ 2 * (1 / xstar - 1))) = xstar := by
          unfold lorentzK
          rw [Real.sq_sqrt (le_of_lt hq2_pos)]
          have hΛ2_ne : Λ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hΛ)
          have hx_ne : xstar ≠ 0 := ne_of_gt hx_pos
          field_simp [hΛ2_ne, hx_ne]
          ring
        rw [hKstar]
        apply div_neg_of_neg_of_pos _ hτ_pos
        have hG_ne : G ≠ 0 := ne_of_gt hG_pos
        have hval : 1 - gEE * xstar + G * xstar ^ 2 = (4 * G - gEE ^ 2) / (4 * G) := by
          dsimp only [xstar]
          field_simp [hG_ne]
          ring
        rw [hval]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · unfold wcTrace wcDet lorentzK
    norm_num

theorem solution_wave_instability_dichotomy_and_refutation :
    TargetWaveInstabilityDichotomyAndRefutation := by
  refine ⟨?_, ?_⟩
  · intro τE τI bEE bII ΛEE ΛII SEp SIp hτE hτI hbEE hbII hΛEE hΛII hSEp hSIp htr0 hcond q
    unfold wcTrace at htr0 ⊢
    rw [lorentzK_zero ΛEE hΛEE, lorentzK_zero ΛII hΛII, mul_one, mul_one] at htr0
    have hKEE_pos : 0 < lorentzK ΛEE q := div_pos (sq_pos_of_pos hΛEE) (by nlinarith)
    have hKEE_le1 : lorentzK ΛEE q ≤ 1 := by
      unfold lorentzK; rw [div_le_one (by nlinarith)]; nlinarith
    rcases hcond with rfl | hΛle
    · simp only [mul_zero, zero_mul, sub_zero] at htr0 ⊢
      have hmono : (-1 + SEp * bEE * lorentzK ΛEE q) / τE ≤ (-1 + SEp * bEE) / τE := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hτE)
        have : SEp * bEE * lorentzK ΛEE q ≤ SEp * bEE :=
          mul_le_of_le_one_right (mul_nonneg (le_of_lt hSEp) hbEE) hKEE_le1
        linarith
      linarith
    · have hKle : lorentzK ΛEE q ≤ lorentzK ΛII q := by
        unfold lorentzK
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        have hsq : ΛEE ^ 2 ≤ ΛII ^ 2 := by nlinarith
        nlinarith [sq_nonneg q]
      set B := SEp * bEE / τE
      set A := SIp * bII / τI
      have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg (le_of_lt hSIp) hbII) (le_of_lt hτI)
      have htr0_eq : (-1 + SEp * bEE) / τE + (-1 - SIp * bII) / τI =
          -(1 / τE) - 1 / τI + (B - A) := by
        dsimp only [B, A]; ring
      have htr0' : -(1 / τE) - 1 / τI + (B - A) < 0 := by linarith
      have htrq : (-1 + SEp * bEE * lorentzK ΛEE q) / τE + (-1 - SIp * bII * lorentzK ΛII q) / τI =
          -(1 / τE) - 1 / τI + (B * lorentzK ΛEE q - A * lorentzK ΛII q) := by
        dsimp only [B, A]; ring
      rw [htrq]
      have h1 : B * lorentzK ΛEE q - A * lorentzK ΛII q ≤ (B - A) * lorentzK ΛEE q := by
        have : A * lorentzK ΛEE q ≤ A * lorentzK ΛII q := mul_le_mul_of_nonneg_left hKle hA_nn
        linarith
      by_cases hBA : B ≤ A
      · have h2 : (B - A) * lorentzK ΛEE q ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hKEE_pos)
        have hτ1 : 0 < 1 / τE := div_pos one_pos hτE
        have hτ2 : 0 < 1 / τI := div_pos one_pos hτI
        linarith
      · push Not at hBA
        have h2 : (B - A) * lorentzK ΛEE q ≤ B - A :=
          mul_le_of_le_one_right (by linarith) hKEE_le1
        linarith
  · dsimp only
    have hE0 : (1 / 2 : ℝ) = sigmoid 1 4 2 (4 * (1 / 2) - 10 * (1 / 2) + 5) := by
      unfold sigmoid; norm_num
    have hI0 : (1 / 2 : ℝ) = sigmoid 1 4 6 (10 * (1 / 2) - 3 * (1 / 2) + 5 / 2) := by
      unfold sigmoid; norm_num
    have hSEp : sigmoidDeriv 1 4 2 (4 * (1 / 2) - 10 * (1 / 2) + 5) = 1 := by
      unfold sigmoidDeriv sigmoid; norm_num
    have hSIp : sigmoidDeriv 1 4 6 (10 * (1 / 2) - 3 * (1 / 2) + 5 / 2) = 1 := by
      unfold sigmoidDeriv sigmoid; norm_num
    refine ⟨hE0, hI0, hSEp, hSIp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSEp, hSIp]; unfold wcTrace lorentzK; norm_num
    · rw [hSEp, hSIp]; unfold wcDet lorentzK; norm_num
    · intro q
      rw [hSEp, hSIp]
      unfold wcDet lorentzK
      have hd1 : (0 : ℝ) < 10 ^ 2 + q ^ 2 := by nlinarith
      have hd2 : (0 : ℝ) < 1 ^ 2 + q ^ 2 := by nlinarith
      have hd1_ne : (10 : ℝ) ^ 2 + q ^ 2 ≠ 0 := ne_of_gt hd1
      have hd2_ne : (1 : ℝ) ^ 2 + q ^ 2 ≠ 0 := ne_of_gt hd2
      have hrew : ((-1 + 1 * 4 * (10 ^ 2 / (10 ^ 2 + q ^ 2))) *
          (-1 - 1 * 3 * (1 ^ 2 / (1 ^ 2 + q ^ 2))) +
          1 * 10 * (10 ^ 2 / (10 ^ 2 + q ^ 2)) * (1 * 10 * (10 ^ 2 / (10 ^ 2 + q ^ 2)))) / (1 * 1) =
          (q ^ 2 * ((q ^ 2 - 98) ^ 2 + 959596) + 880000) / ((1 ^ 2 + q ^ 2) * (10 ^ 2 + q ^ 2) ^ 2) := by
        field_simp [hd1_ne, hd2_ne]
        ring
      rw [hrew]
      apply div_pos
      · nlinarith [sq_nonneg q, sq_nonneg (q ^ 2 - 98)]
      · exact mul_pos hd2 (sq_pos_of_pos hd1)
    · rw [hSEp, hSIp]; unfold wcTrace lorentzK; norm_num
    · rw [hSEp, hSIp]; unfold wcTrace lorentzK; norm_num
    · rw [hSEp, hSIp]; unfold wcTrace wcDet lorentzK; norm_num
    · rw [hSEp, hSIp]; unfold wcTrace wcDet lorentzK; norm_num

private lemma ouSpatialPSD_entries (A D : Matrix (Fin 2) (Fin 2) ℝ) (hD10 : D 1 0 = D 0 1) :
    let tr := A 0 0 + A 1 1
    let det := A 0 0 * A 1 1 - A 0 1 * A 1 0
    ouSpatialPSD A D 0 0 =
      (det * D 0 0 + A 1 1 ^ 2 * D 0 0 - 2 * A 0 1 * A 1 1 * D 0 1 + A 0 1 ^ 2 * D 1 1) /
        (2 * tr * det) ∧
    ouSpatialPSD A D 0 1 =
      (det * D 0 1 - A 1 1 * A 1 0 * D 0 0 + (A 1 1 * A 0 0 + A 0 1 * A 1 0) * D 0 1 -
        A 0 1 * A 0 0 * D 1 1) / (2 * tr * det) ∧
    ouSpatialPSD A D 1 0 =
      (det * D 0 1 - A 1 1 * A 1 0 * D 0 0 + (A 1 1 * A 0 0 + A 0 1 * A 1 0) * D 0 1 -
        A 0 1 * A 0 0 * D 1 1) / (2 * tr * det) ∧
    ouSpatialPSD A D 1 1 =
      (det * D 1 1 + A 1 0 ^ 2 * D 0 0 - 2 * A 1 0 * A 0 0 * D 0 1 + A 0 0 ^ 2 * D 1 1) /
        (2 * tr * det) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [ouSpatialPSD, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.trace_fin_two,
      Matrix.det_fin_two, smul_eq_mul, Fin.sum_univ_two, hD10,
      ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
     ring)

theorem solution_ou_lyapunov_psd_and_critical_slowing :
    TargetOULyapunovPSDAndCriticalSlowing := by
  refine ⟨?_, ?_, ?_⟩
  · intro A D htr hdet hDsym
    dsimp only
    have hD10 : D 1 0 = D 0 1 := by
      have h := congrFun (congrFun hDsym 0) 1
      simpa [Matrix.transpose_apply] using h
    have htr' : A 0 0 + A 1 1 ≠ 0 := by
      simpa [Matrix.trace_fin_two] using htr
    have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
      simpa [Matrix.det_fin_two] using hdet
    have h2td : 2 * (A 0 0 + A 1 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) htr') hdet'
    rcases ouSpatialPSD_entries A D hD10 with ⟨g00, g01, g10, g11⟩
    have hsym : (ouSpatialPSD A D).transpose = ouSpatialPSD A D := by
      ext i j
      revert i j
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · rfl
      · simpa [Matrix.transpose_apply] using g10.trans g01.symm
      · simpa [Matrix.transpose_apply] using g01.trans g10.symm
      · rfl
    have hlyap : A * ouSpatialPSD A D + ouSpatialPSD A D * A.transpose = D := by
      ext i j
      revert i j
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rw [g00, g01, g10]; apply mul_right_cancel₀ h2td; field_simp [h2td]; ring
      · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rw [g00, g01, g11]; apply mul_right_cancel₀ h2td; field_simp [h2td]; ring
      · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        have hdet'' : A 0 0 * A 1 1 - A 1 0 * A 0 1 ≠ 0 := by rw [mul_comm (A 1 0)]; exact hdet'
        rw [g00, g10, g11, hD10]; field_simp [h2td, hdet', hdet'', htr']; ring
      · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        have hdet'' : A 0 0 * A 1 1 - A 1 0 * A 0 1 ≠ 0 := by rw [mul_comm (A 1 0)]; exact hdet'
        rw [g01, g10, g11]; field_simp [h2td, hdet', hdet'', htr']; ring
    refine ⟨hsym, hlyap, ?_⟩
    intro X hX
    set Y := X - ouSpatialPSD A D
    have hY0 : A * Y + Y * A.transpose = 0 := by
      dsimp only [Y]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have : A * X + X * A.transpose - (A * ouSpatialPSD A D + ouSpatialPSD A D * A.transpose) = 0 := by
        rw [hX, hlyap, sub_self]
      ext i j
      have hij := congrFun (congrFun this i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hij ⊢
      linarith
    have e00 : 2 * A 0 0 * Y 0 0 + A 0 1 * Y 1 0 + A 0 1 * Y 0 1 = 0 := by
      have h := congrFun (congrFun hY0 0) 0
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_two] at h
      linarith
    have e01 : A 0 0 * Y 0 1 + A 0 1 * Y 1 1 + Y 0 0 * A 1 0 + Y 0 1 * A 1 1 = 0 := by
      have h := congrFun (congrFun hY0 0) 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_two] at h
      linarith
    have e10 : A 1 0 * Y 0 0 + A 1 1 * Y 1 0 + Y 1 0 * A 0 0 + Y 1 1 * A 0 1 = 0 := by
      have h := congrFun (congrFun hY0 1) 0
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_two] at h
      linarith
    have e11 : A 1 0 * Y 0 1 + A 1 0 * Y 1 0 + 2 * A 1 1 * Y 1 1 = 0 := by
      have h := congrFun (congrFun hY0 1) 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_two] at h
      linarith
    have hY_skew : Y 0 1 = Y 1 0 := by
      have hsub : (A 0 0 + A 1 1) * (Y 0 1 - Y 1 0) = 0 := by linarith
      have := (mul_eq_zero.mp hsub).resolve_left htr'
      linarith
    have hY00 : Y 0 0 = 0 := by
      have hcomb : 2 * (A 0 0 + A 1 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * Y 0 0 = 0 := by
        rw [hY_skew] at e00 e01 e11
        linear_combination
          (A 1 1 ^ 2 + A 0 0 * A 1 1 - A 0 1 * A 1 0) * e00 -
          2 * A 0 1 * A 1 1 * e01 + A 0 1 ^ 2 * e11
      exact (mul_eq_zero.mp hcomb).resolve_left h2td
    have hY11 : Y 1 1 = 0 := by
      have hcomb : 2 * (A 0 0 + A 1 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * Y 1 1 = 0 := by
        rw [hY_skew] at e00 e01 e11
        linear_combination
          A 1 0 ^ 2 * e00 - 2 * A 0 0 * A 1 0 * e01 +
          (A 0 0 ^ 2 + A 0 0 * A 1 1 - A 0 1 * A 1 0) * e11
      exact (mul_eq_zero.mp hcomb).resolve_left h2td
    have hY01 : Y 0 1 = 0 := by
      rw [hY00, hY11] at e01
      have hmul : (A 0 0 + A 1 1) * Y 0 1 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left htr'
    have hY10 : Y 1 0 = 0 := by linarith
    have hYij : ∀ i j : Fin 2, Y i j = 0 :=
      Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨hY00, hY01⟩, Fin.forall_fin_two.mpr ⟨hY10, hY11⟩⟩
    ext i j
    have hij := hYij i j
    dsimp only [Y] at hij
    simp only [Matrix.sub_apply] at hij
    linarith
  · intro A D1 D2 htr hdet hD1 hD2
    dsimp only
    have htr' : 0 < A 0 0 + A 1 1 := by simpa [Matrix.trace_fin_two] using htr
    have hdet' : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by simpa [Matrix.det_fin_two] using hdet
    have hden_pos : 0 < 2 * (A 0 0 + A 1 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) :=
      mul_pos (mul_pos (by norm_num) htr') hdet'
    have hD10 : (!![D1, 0; 0, D2] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
        (!![D1, 0; 0, D2] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by simp
    rcases ouSpatialPSD_entries A !![D1, 0; 0, D2] hD10 with ⟨g00, g01, g10, g11⟩
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at g00 g01 g10 g11
    have hG00 : (ouSpatialPSD A !![D1, 0; 0, D2]) 0 0 =
        (D1 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) + A 1 1 ^ 2) + D2 * A 0 1 ^ 2) /
          (2 * (A 0 0 + A 1 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)) := by
      rw [g00]; ring
    have hG11 : (ouSpatialPSD A !![D1, 0; 0, D2]) 1 1 =
        (D1 * A 1 0 ^ 2 + D2 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) + A 0 0 ^ 2)) /
          (2 * (A 0 0 + A 1 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)) := by
      rw [g11]; ring
    have hdetG : (ouSpatialPSD A !![D1, 0; 0, D2]).det =
        ((D1 * A 1 0 - D2 * A 0 1) ^ 2 + D1 * D2 * A.trace ^ 2) /
          (4 * A.trace ^ 2 * A.det) := by
      rw [Matrix.det_fin_two, g00, g01, g10, g11, Matrix.trace_fin_two, Matrix.det_fin_two]
      have htr_ne : A 0 0 + A 1 1 ≠ 0 := ne_of_gt htr'
      have hdet_ne : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := ne_of_gt hdet'
      field_simp [htr_ne, hdet_ne]
      ring
    refine ⟨?_, ?_, hdetG, ?_⟩
    · rw [hG00]
      apply div_pos _ hden_pos
      nlinarith [sq_nonneg (A 1 1), sq_nonneg (A 0 1)]
    · rw [hG11]
      apply div_pos _ hden_pos
      nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 0 0)]
    · rw [hdetG]
      apply div_pos
      · have h1 : 0 < D1 * D2 * A.trace ^ 2 := mul_pos (mul_pos hD1 hD2) (sq_pos_of_pos htr)
        nlinarith [sq_nonneg (D1 * A 1 0 - D2 * A 0 1)]
      · exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos htr)) hdet
  · intro τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp q c1 c2
      hτE hτI hbII hΛII hSIp hc1
    dsimp only
    set A := -(wcJacobian τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp q)
    set D1 := (c1 / τE) ^ 2
    set D2 := (c2 / τI) ^ 2
    intro htr hdet
    have hD1_pos : 0 < D1 := sq_pos_of_pos (div_pos hc1 hτE)
    have hD2_nn : 0 ≤ D2 := sq_nonneg _
    have hden_pos : 0 < 2 * A.trace * A.det := mul_pos (mul_pos (by norm_num) htr) hdet
    have hD10 : (!![D1, 0; 0, D2] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
        (!![D1, 0; 0, D2] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by simp
    rcases ouSpatialPSD_entries A !![D1, 0; 0, D2] hD10 with ⟨g00, _, _, _⟩
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at g00
    have hG00 : (ouSpatialPSD A !![D1, 0; 0, D2]) 0 0 =
        (D1 * (A.det + A 1 1 ^ 2) + D2 * A 0 1 ^ 2) / (2 * A.trace * A.det) := by
      rw [g00, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    have hA11_ge : 1 / τI ≤ A 1 1 := by
      dsimp only [A]
      unfold wcJacobian lorentzK
      simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hK_pos : 0 < ΛII ^ 2 / (ΛII ^ 2 + q ^ 2) := div_pos (sq_pos_of_pos hΛII) (by nlinarith)
      have hterm : 0 ≤ SIp * bII * (ΛII ^ 2 / (ΛII ^ 2 + q ^ 2)) :=
        mul_nonneg (mul_nonneg (le_of_lt hSIp) hbII) (le_of_lt hK_pos)
      rw [← neg_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hτI)
      linarith
    have hA11_sq : (1 / τI) ^ 2 ≤ A 1 1 ^ 2 := by
      have hinv : 0 < 1 / τI := div_pos one_pos hτI
      nlinarith
    rw [hG00]
    have hterm_nn : 0 ≤ D1 * A 1 1 ^ 2 + D2 * A 0 1 ^ 2 :=
      add_nonneg (mul_nonneg (le_of_lt hD1_pos) (sq_nonneg _)) (mul_nonneg hD2_nn (sq_nonneg _))
    constructor
    · rw [div_le_div_iff₀ (mul_pos (by norm_num) htr) hden_pos]
      have h1 : 0 ≤ (D1 * A 1 1 ^ 2 + D2 * A 0 1 ^ 2) * (2 * A.trace) :=
        mul_nonneg hterm_nn (le_of_lt (mul_pos (by norm_num) htr))
      linarith
    · have hden2 : 0 < 2 * τI ^ 2 * A.trace * A.det :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hτI)) htr) hdet
      rw [div_le_div_iff₀ hden2 hden_pos]
      have hτI2_ne : τI ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hτI)
      have hmul_sq : 1 ≤ τI ^ 2 * A 1 1 ^ 2 := by
        have h1 : τI ^ 2 * (1 / τI) ^ 2 ≤ τI ^ 2 * A 1 1 ^ 2 :=
          mul_le_mul_of_nonneg_left hA11_sq (le_of_lt (sq_pos_of_pos hτI))
        have h2 : τI ^ 2 * (1 / τI) ^ 2 = 1 := by field_simp [hτI2_ne]
        linarith
      have hnum_ge : D1 ≤ (D1 * (A.det + A 1 1 ^ 2) + D2 * A 0 1 ^ 2) * τI ^ 2 := by
        have h1 : D1 ≤ D1 * (τI ^ 2 * A 1 1 ^ 2) := le_mul_of_one_le_right (le_of_lt hD1_pos) hmul_sq
        have h2 : 0 ≤ (D1 * A.det + D2 * A 0 1 ^ 2) * τI ^ 2 :=
          mul_nonneg (add_nonneg (mul_nonneg (le_of_lt hD1_pos) (le_of_lt hdet))
            (mul_nonneg hD2_nn (sq_nonneg _))) (sq_nonneg τI)
        linarith
      have hscaled := mul_le_mul_of_nonneg_right hnum_ge (le_of_lt hden_pos)
      linarith

theorem solution_printed_equations_errata_audit :
    TargetPrintedEquationsErrataAudit := by
  refine ⟨?_, ?_, ?_⟩
  · intro τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp hτE _hτI hbEE hΛEE hSEp
    dsimp only
    constructor
    · intro q
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : ((-1 + SEp * bEE * lorentzK ΛEE q) / τE +
          (-1 + SIp * bEI * lorentzK ΛEI q - SIp * bII * lorentzK ΛII q) / τI) ^ 2 -
          4 * ((-1 + SEp * bEE * lorentzK ΛEE q) / τE *
            ((-1 + SIp * bEI * lorentzK ΛEI q - SIp * bII * lorentzK ΛII q) / τI) -
            -(SEp * bIE * lorentzK ΛIE q) / τE * 0) =
          ((-1 + SEp * bEE * lorentzK ΛEE q) / τE -
            (-1 + SIp * bEI * lorentzK ΛEI q - SIp * bII * lorentzK ΛII q) / τI) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
    · intro h0 q
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one] at h0 ⊢
      rw [lorentzK_zero ΛEE hΛEE, mul_one] at h0
      have hKle : lorentzK ΛEE q ≤ 1 := by
        unfold lorentzK
        rw [div_le_one (by nlinarith)]; nlinarith
      have h1 : SEp * bEE * lorentzK ΛEE q ≤ SEp * bEE :=
        mul_le_of_le_one_right (mul_nonneg (le_of_lt hSEp) hbEE) hKle
      have h2 : (-1 + SEp * bEE * lorentzK ΛEE q) / τE ≤ (-1 + SEp * bEE) / τE :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hτE)
      linarith
  · intro τE τI hτE hτI
    have hτI_ne : τI ≠ 0 := ne_of_gt hτI
    have hτE_ne : τE ≠ 0 := ne_of_gt hτE
    constructor
    · intro h
      have h1 : τE / τI ^ 2 = τE / τI := by linarith
      field_simp [hτI_ne] at h1
      have h2 : τE * (1 - τI) = 0 := by nlinarith
      have h3 := (mul_eq_zero.mp h2).resolve_left hτE_ne
      linarith
    · intro h; rw [h]; norm_num
  · norm_num

end BioProblems.Proofs.StochasticWilsonCowanPrecursors
