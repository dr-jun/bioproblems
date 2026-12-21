import BioProblems.Statements.CancerResistanceOptimalControl

/-!
# Verified Proofs for Optimal Control & Singular Arc Suboptimality in Cancer Drug Resistance

Machine-checked Lean 4 proofs for Greene JM, Sanchez-Tapia C & Sontag ED (2020),
*Frontiers in Bioengineering and Biotechnology* 8:501 (`PMC7325889`):
1. Simplex positive invariance, Proposition 2 volume Lie derivative, Proposition 8 determinant
   positivity `det A(x) > 0`, and Theorem 9 abnormal constancy
   (`solution_simplex_invariance_and_linear_independence`).
2. Exact Lie bracket decomposition `[f, g] = γ f + β g` (Eqs. 34–39), Proposition 10 singular
   line `a x_1 + b x_2 = c`, and exact slope `-a / b` (`solution_lie_bracket_and_singular_line`).
3. Exact singular feedback control `u_s(x)` with refutation of printed Eq. (52) `x_2`-denominator
   erratum, exact iterated Lie bracket Eq. (63) on `L`, and Theorem 16 Legendre–Clebsch violation
   (`solution_singular_control_erratum_and_legendre_clebsch`).
-/

namespace BioProblems.Proofs.CancerResistanceOptimalControl

open BioProblems.Statements.CancerResistanceOptimalControl

private lemma detFG_formula (p : ResistanceParams) (x1 x2 : ℝ) :
    detFG p x1 x2 =
      p.α * x1 ^ 2 * kappa x1 x2 + p.pr * (p.α + p.d) * x1 * x2 * kappa x1 x2 + p.ε * p.d * x1 ^ 2 := by
  unfold detFG driftF ctrlG kappa
  ring

private lemma detFG_pos_of_pos {p : ResistanceParams} (hp : p.IsValid)
    {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 ≤ x2) (hsum : x1 + x2 ≤ 1) :
    0 < detFG p x1 x2 := by
  rw [detFG_formula]
  rcases hp with ⟨hε, hα, hd, hpr0, _⟩
  have hκ : 0 ≤ kappa x1 x2 := by unfold kappa; linarith
  have h1 : 0 ≤ p.α * x1 ^ 2 * kappa x1 x2 :=
    mul_nonneg (mul_nonneg (le_of_lt hα) (sq_nonneg x1)) hκ
  have h2 : 0 ≤ p.pr * (p.α + p.d) * x1 * x2 * kappa x1 x2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpr0 (by linarith)) (le_of_lt hx1)) hx2) hκ
  have h3 : 0 < p.ε * p.d * x1 ^ 2 := mul_pos (mul_pos hε hd) (sq_pos_of_pos hx1)
  linarith

theorem solution_simplex_invariance_and_linear_independence :
    TargetSimplexInvarianceAndLinearIndependence := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp u x1 x2 hu hx1 hx2 _
    rcases hp with ⟨hε, hα, hd, _, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      subst h0
      unfold totalRHS driftF ctrlG
      ring
    · intro h0
      subst h0
      unfold totalRHS driftF ctrlG
      dsimp only
      have h1 : 0 ≤ (p.ε + u * p.α) * x1 := mul_nonneg (by nlinarith) hx1
      linarith
    · intro h1
      unfold totalRHS driftF ctrlG kappa
      dsimp only
      have hκ : 1 - (x1 + x2) = 0 := by linarith
      rw [hκ]
      have hkill : 0 ≤ u * p.d * x1 := mul_nonneg (mul_nonneg hu (le_of_lt hd)) hx1
      linarith
  · intro p _ M Vc x1 x2 _ _ hsum
    unfold totalRHS driftF ctrlG kappa
    dsimp only
    rw [hsum]
    have hx2 : x2 = Vc - x1 := by linarith
    rw [hx2]
    ring
  · intro p hp x1 x2 hx1 hx2 hsum
    have hform := detFG_formula p x1 x2
    refine ⟨hform, ?_, ?_⟩
    · constructor
      · intro hpos
        by_contra hle
        have h0 : x1 = 0 := by linarith
        subst h0
        rw [hform] at hpos
        simp at hpos
      · intro hx1_pos
        exact detFG_pos_of_pos hp hx1_pos hx2 hsum
    · intro hx1_pos lam1 lam2 hf hg
      have hdet_ne : detFG p x1 x2 ≠ 0 := ne_of_gt (detFG_pos_of_pos hp hx1_pos hx2 hsum)
      unfold detFG at hdet_ne
      have h1 : lam1 * ((driftF p x1 x2).1 * (ctrlG p x1 x2).2 -
          (driftF p x1 x2).2 * (ctrlG p x1 x2).1) = 0 := by
        calc lam1 * ((driftF p x1 x2).1 * (ctrlG p x1 x2).2 -
              (driftF p x1 x2).2 * (ctrlG p x1 x2).1)
            = (lam1 * (driftF p x1 x2).1 + lam2 * (driftF p x1 x2).2) * (ctrlG p x1 x2).2 -
              (lam1 * (ctrlG p x1 x2).1 + lam2 * (ctrlG p x1 x2).2) * (driftF p x1 x2).2 := by ring
          _ = 0 * (ctrlG p x1 x2).2 - 0 * (driftF p x1 x2).2 := by rw [hf, hg]
          _ = 0 := by ring
      have h2 : lam2 * ((driftF p x1 x2).1 * (ctrlG p x1 x2).2 -
          (driftF p x1 x2).2 * (ctrlG p x1 x2).1) = 0 := by
        calc lam2 * ((driftF p x1 x2).1 * (ctrlG p x1 x2).2 -
              (driftF p x1 x2).2 * (ctrlG p x1 x2).1)
            = (lam1 * (ctrlG p x1 x2).1 + lam2 * (ctrlG p x1 x2).2) * (driftF p x1 x2).1 -
              (lam1 * (driftF p x1 x2).1 + lam2 * (driftF p x1 x2).2) * (ctrlG p x1 x2).1 := by ring
          _ = 0 * (driftF p x1 x2).1 - 0 * (ctrlG p x1 x2).1 := by rw [hf, hg]
          _ = 0 := by ring
      exact ⟨(mul_eq_zero.mp h1).resolve_right hdet_ne, (mul_eq_zero.mp h2).resolve_right hdet_ne⟩

theorem solution_lie_bracket_and_singular_line : TargetLieBracketAndSingularLine := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hε, hα, hd, hpr0, hpr1⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold coeffA
      exact mul_pos hα (add_pos (by linarith) (div_pos hd (by linarith)))
    · unfold coeffB
      have h1 : 0 < p.α * (1 - p.pr) := mul_pos hα (by linarith)
      have h2 : 0 ≤ p.d * p.pr := mul_nonneg (le_of_lt hd) hpr0
      linarith
    · unfold coeffC
      have h1 : 0 < p.α * (1 - p.pr) := mul_pos hα (by linarith)
      have h2 : 0 < p.ε * p.d := mul_pos hε hd
      linarith
  · intro p hp x1 x2 hx1 hx2 hsum
    have hdet_pos : 0 < detFG p x1 x2 := detFG_pos_of_pos hp hx1 hx2 hsum
    have hdet_ne : detFG p x1 x2 ≠ 0 := ne_of_gt hdet_pos
    rcases hp with ⟨_, hα, hd, _, _⟩
    have hαd_pos : 0 < p.α + p.d := by linarith
    have hαd_ne : p.α + p.d ≠ 0 := ne_of_gt hαd_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← mul_left_inj' hdet_ne]
      unfold gammaCoeff betaCoeff
      have hcancel1 :
          (-((p.α + p.d) * x1 ^ 2 / detFG p x1 x2) * (coeffA p * x1 + coeffB p * x2 - coeffC p) *
              (driftF p x1 x2).1 +
            x1 ^ 2 / detFG p x1 x2 *
              (p.α * (1 - p.pr) * kappa x1 x2 * (kappa x1 x2 - p.ε) +
                p.ε * p.d * (x1 + p.pr * x2 + kappa x1 x2 - p.ε)) * (ctrlG p x1 x2).1) *
            detFG p x1 x2 =
          -((p.α + p.d) * x1 ^ 2) * (coeffA p * x1 + coeffB p * x2 - coeffC p) * (driftF p x1 x2).1 +
            x1 ^ 2 * (p.α * (1 - p.pr) * kappa x1 x2 * (kappa x1 x2 - p.ε) +
              p.ε * p.d * (x1 + p.pr * x2 + kappa x1 x2 - p.ε)) * (ctrlG p x1 x2).1 := by
        field_simp [hdet_ne]
      rw [hcancel1]
      unfold lieBracketFG coeffA coeffB coeffC detFG driftF ctrlG kappa
      dsimp only
      field_simp [hαd_ne]
      ring
    · rw [← mul_left_inj' hdet_ne]
      unfold gammaCoeff betaCoeff
      have hcancel2 :
          (-((p.α + p.d) * x1 ^ 2 / detFG p x1 x2) * (coeffA p * x1 + coeffB p * x2 - coeffC p) *
              (driftF p x1 x2).2 +
            x1 ^ 2 / detFG p x1 x2 *
              (p.α * (1 - p.pr) * kappa x1 x2 * (kappa x1 x2 - p.ε) +
                p.ε * p.d * (x1 + p.pr * x2 + kappa x1 x2 - p.ε)) * (ctrlG p x1 x2).2) *
            detFG p x1 x2 =
          -((p.α + p.d) * x1 ^ 2) * (coeffA p * x1 + coeffB p * x2 - coeffC p) * (driftF p x1 x2).2 +
            x1 ^ 2 * (p.α * (1 - p.pr) * kappa x1 x2 * (kappa x1 x2 - p.ε) +
              p.ε * p.d * (x1 + p.pr * x2 + kappa x1 x2 - p.ε)) * (ctrlG p x1 x2).2 := by
        field_simp [hdet_ne]
      rw [hcancel2]
      unfold lieBracketFG coeffA coeffB coeffC detFG driftF ctrlG kappa
      dsimp only
      field_simp [hαd_ne]
      ring
    · unfold gammaCoeff
      have hfac_ne : -((p.α + p.d) * x1 ^ 2 / detFG p x1 x2) ≠ 0 :=
        ne_of_lt (neg_lt_zero.mpr (div_pos (mul_pos hαd_pos (sq_pos_of_pos hx1)) hdet_pos))
      rw [mul_eq_zero]
      constructor
      · intro h
        have h0 := h.resolve_left hfac_ne
        linarith
      · intro h
        exact Or.inr (by linarith)
    · unfold gammaCoeff
      have hfac_pos : 0 < (p.α + p.d) * x1 ^ 2 / detFG p x1 x2 :=
        div_pos (mul_pos hαd_pos (sq_pos_of_pos hx1)) hdet_pos
      have hrew : -((p.α + p.d) * x1 ^ 2 / detFG p x1 x2) * (coeffA p * x1 + coeffB p * x2 - coeffC p) =
          ((p.α + p.d) * x1 ^ 2 / detFG p x1 x2) * (coeffC p - (coeffA p * x1 + coeffB p * x2)) := by
        ring
      rw [hrew, mul_pos_iff_of_pos_left hfac_pos]
      constructor <;> intro h <;> linarith
  · intro p hp x1 y1 x2 y2 h1 h2 hne
    rcases hp with ⟨_, hα, hd, hpr0, hpr1⟩
    have hb_pos : 0 < coeffB p := by
      unfold coeffB
      have ha : 0 < p.α * (1 - p.pr) := mul_pos hα (by linarith)
      have hb : 0 ≤ p.d * p.pr := mul_nonneg (le_of_lt hd) hpr0
      linarith
    have hb_ne : coeffB p ≠ 0 := ne_of_gt hb_pos
    have hdx_ne : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne
    rw [div_eq_iff hdx_ne]
    field_simp [hb_ne]
    linarith

theorem solution_singular_control_erratum_and_legendre_clebsch :
    TargetSingularControlErratumAndLegendreClebsch := by
  have hden_id : ∀ (p : ResistanceParams), p.IsValid →
      coeffA p * (p.α + p.d) - coeffB p * p.α = 2 * p.α * (1 - p.pr) * p.d ∧
      0 < 2 * p.α * (1 - p.pr) * p.d := by
    intro p hp
    rcases hp with ⟨_, hα, hd, _, hpr1⟩
    have hαd_ne : p.α + p.d ≠ 0 := ne_of_gt (by linarith)
    constructor
    · unfold coeffA coeffB
      field_simp [hαd_ne]
      ring
    · exact mul_pos (mul_pos (mul_pos (by norm_num) hα) (by linarith)) hd
  refine ⟨hden_id, ?_, ?_, ?_⟩
  · intro p hp x1 x2 u hx1
    obtain ⟨hid, hpos⟩ := hden_id p hp
    have hden_pos : 0 < 2 * p.α * (1 - p.pr) * p.d * x1 := mul_pos hpos hx1
    have hden_ne : 2 * p.α * (1 - p.pr) * p.d * x1 ≠ 0 := ne_of_gt hden_pos
    have hrew :
        coeffA p * (totalRHS p u x1 x2).1 + coeffB p * (totalRHS p u x1 x2).2 =
        (kappa x1 x2 * (coeffA p * x1 + p.pr * coeffB p * x2) + p.ε * (coeffB p - coeffA p) * x1) -
          (coeffA p * (p.α + p.d) - coeffB p * p.α) * x1 * u := by
      unfold totalRHS driftF ctrlG
      dsimp only
      ring
    rw [hrew, hid]
    unfold singularControlCorr
    constructor
    · intro h0
      rw [eq_div_iff hden_ne]
      linarith
    · intro hu
      rw [hu, mul_div_cancel₀ _ hden_ne]
      ring
  · -- Concrete counterexample witness refuting printed Eq. (52) denominator x2
    let p : ResistanceParams := { ε := 1 / 100, α := 1 / 10, d := 1, pr := 1 / 5 }
    -- Choose x1 = 1/4, solve a * x1 + b * x2 = c => x2 = (9/100 - 47/1100) / (7/25) = 52/1100 * 25/7 = 13/77
    refine ⟨p, 1 / 4, 13 / 77, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ResistanceParams.IsValid; norm_num
    · norm_num
    · norm_num
    · norm_num
    · unfold coeffA coeffB coeffC; norm_num
    · unfold totalRHS driftF ctrlG singularControlPrinted coeffA coeffB kappa
      norm_num
  · intro p hp x1 x2 hx1 hx2 hsum hL
    have hdet_pos : 0 < detFG p x1 x2 := detFG_pos_of_pos hp hx1 hx2 hsum
    have hdet_ne : detFG p x1 x2 ≠ 0 := ne_of_gt hdet_pos
    rcases hp with ⟨_, hα, hd, _, hpr1⟩
    have hαd_pos : 0 < p.α + p.d := by linarith
    have hαd_ne : p.α + p.d ≠ 0 := ne_of_gt hαd_pos
    have hx1_ne : x1 ≠ 0 := ne_of_gt hx1
    have hg1_ne : -(p.α + p.d) * x1 ≠ 0 := ne_of_lt (by nlinarith)
    have hlg_pos : 0 < lgGammaOnL p x1 x2 := by
      unfold lgGammaOnL
      exact div_pos
        (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hα) hd) hαd_pos) (by linarith))
          (pow_pos hx1 3))
        hdet_pos
    have hcomp1 : (iteratedLieBracketGFG p x1 x2).1 =
        lgGammaOnL p x1 x2 * (driftF p x1 x2).1 + lgBetaOnL p x1 x2 * (ctrlG p x1 x2).1 := by
      unfold lgBetaOnL ctrlG
      dsimp only
      rw [div_mul_cancel₀ _ hg1_ne]
      ring
    have hcomp2 : (iteratedLieBracketGFG p x1 x2).2 =
        lgGammaOnL p x1 x2 * (driftF p x1 x2).2 + lgBetaOnL p x1 x2 * (ctrlG p x1 x2).2 := by
      have hline : p.α * ((1 - p.pr) * (p.α + p.d) + p.d) * x1 +
          (p.α * (1 - p.pr) + p.d * p.pr) * (p.α + p.d) * x2 -
          (p.α * (1 - p.pr) + p.ε * p.d) * (p.α + p.d) = 0 := by
        have hmul : (coeffA p * x1 + coeffB p * x2 - coeffC p) * (p.α + p.d) = 0 := by
          rw [sub_eq_zero.mpr hL, zero_mul]
        unfold coeffA coeffB coeffC at hmul
        field_simp [hαd_ne] at hmul
        linarith
      -- Eliminate lgBetaOnL and cancel detFG using f2*g1 - f1*g2 = -detFG!
      rw [← mul_left_inj' hg1_ne]
      have hsimp_rhs :
          (lgGammaOnL p x1 x2 * (driftF p x1 x2).2 + lgBetaOnL p x1 x2 * (ctrlG p x1 x2).2) *
            (-(p.α + p.d) * x1) =
          (iteratedLieBracketGFG p x1 x2).1 * (ctrlG p x1 x2).2 -
            2 * p.α * p.d * (p.α + p.d) * (1 - p.pr) * x1 ^ 3 := by
        have hdet_eq : (driftF p x1 x2).2 * (-(p.α + p.d) * x1) -
            (driftF p x1 x2).1 * (ctrlG p x1 x2).2 = -detFG p x1 x2 := by
          unfold detFG ctrlG; ring
        unfold lgBetaOnL
        dsimp only
        have hstep :
            (lgGammaOnL p x1 x2 * (driftF p x1 x2).2 +
              ((iteratedLieBracketGFG p x1 x2).1 - lgGammaOnL p x1 x2 * (driftF p x1 x2).1) /
                (-(p.α + p.d) * x1) * (ctrlG p x1 x2).2) * (-(p.α + p.d) * x1) =
            (iteratedLieBracketGFG p x1 x2).1 * (ctrlG p x1 x2).2 +
              lgGammaOnL p x1 x2 *
                ((driftF p x1 x2).2 * (-(p.α + p.d) * x1) - (driftF p x1 x2).1 * (ctrlG p x1 x2).2) := by
          field_simp [hg1_ne]; ring
        rw [hstep, hdet_eq]
        unfold lgGammaOnL
        field_simp [hdet_ne]
        ring
      rw [hsimp_rhs]
      unfold iteratedLieBracketGFG lieBracketFG driftF ctrlG kappa
      dsimp only
      linear_combination -(p.α + p.d) * x1 ^ 2 * hline
    refine ⟨hcomp1, hcomp2, hlg_pos, ?_⟩
    intro lam1 lam2 hlg0 hlf1
    have hval :
        lam1 * (iteratedLieBracketGFG p x1 x2).1 + lam2 * (iteratedLieBracketGFG p x1 x2).2 =
        lgGammaOnL p x1 x2 := by
      rw [hcomp1, hcomp2]
      calc lam1 * (lgGammaOnL p x1 x2 * (driftF p x1 x2).1 + lgBetaOnL p x1 x2 * (ctrlG p x1 x2).1) +
            lam2 * (lgGammaOnL p x1 x2 * (driftF p x1 x2).2 + lgBetaOnL p x1 x2 * (ctrlG p x1 x2).2)
          = lgGammaOnL p x1 x2 * (lam1 * (driftF p x1 x2).1 + lam2 * (driftF p x1 x2).2) +
            lgBetaOnL p x1 x2 * (lam1 * (ctrlG p x1 x2).1 + lam2 * (ctrlG p x1 x2).2) := by ring
        _ = lgGammaOnL p x1 x2 * 1 + lgBetaOnL p x1 x2 * 0 := by rw [hlf1, hlg0]
        _ = lgGammaOnL p x1 x2 := by ring
    exact ⟨hval, by linarith⟩

/- Eqs. (1)–(7), (19)–(20), (28)–(39), (48), (52), (61)–(64), discussion and Fig. 19, original H3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7325889.1/PMC7325889.1.xml -/

theorem solution_ordinary_limit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (v : X → ℝ → ℝ) (c : ℝ) (t : ℕ → ℝ)
    (hc : ∀ s, Continuous fun u => v u s) (ht : Monotone t)
    (h : ∀ n, (safePrefix v c (t n)).Nonempty) :
    ∃ u : X, ∀ n, ∀ s, 0 ≤ s → s ≤ t n → v u s ≤ c := by
  have cl : ∀ n, IsClosed (safePrefix v c (t n)) := by
    intro n
    have e : safePrefix v c (t n) =
        ⋂ s : ℝ, ⋂ (_ : 0 ≤ s), ⋂ (_ : s ≤ t n), {u | v u s ≤ c} := by
      ext u
      simp [safePrefix]
    rw [e]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (hc s) continuous_const
  have sub : ∀ i : ℕ, safePrefix v c (t (i+1)) ⊆ safePrefix v c (t i) := by
    intro i _ hu s hs st
    exact hu s hs (st.trans (ht (Nat.le_succ i)))
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => safePrefix v c (t i)) sub h (cl 0).isCompact cl
  exact ⟨u, Set.mem_iInter.mp hu⟩

theorem solution_exit_cert (band val tol : ℝ) (h : |band-val| ≤ tol) :
    (tol < band → 0 < val) ∧ (val ≤ 0 → band ≤ tol) := by
  have a := (abs_le.mp h).2
  constructor <;> intro h' <;> linarith

theorem solution_pk_volume (s r a b p k w : ℝ) :
    ((1-s-r-k-a)*s+w*r)+((p*(1-s-r)-b-w)*r+k*s)
      = (1-s-r)*(s+p*r)-a*s-b*r := by ring

theorem solution_degenerate_resistant (y e a d u : ℝ) :
    (1-(0+y)-e)*0-(a+d)*u*0=0 ∧
    0*(1-(0+y))*y+(e+a*u)*0=0 := by simp

theorem solution_corrected_resistant (y p : ℝ) (hy : 0 < y) (ht : y < 1) :
    0 < p*(1-y)*y ↔ 0 < p := by
  rw [mul_pos_iff_of_pos_right hy, mul_pos_iff_of_pos_right (sub_pos.mpr ht)]

end BioProblems.Proofs.CancerResistanceOptimalControl
