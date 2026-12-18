import BioProblems.Statements.MeanFieldHHFHNPropagationAudit

/-!
# Verified Proofs: Mean-Field Hodgkin–Huxley & FitzHugh–Nagumo Neural Networks Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.MeanFieldHHFHNPropagationAudit` for Baladron, Fasoli, Faugeras &
Touboul (2012), *Journal of Mathematical Neuroscience* 2:10 (`PMC3497713`).
-/

namespace BioProblems.Proofs.MeanFieldHHFHNPropagationAudit

open BioProblems.Statements.MeanFieldHHFHNPropagationAudit

theorem solution_channel_bump_and_synaptic_invariance :
    TargetChannelBumpAndSynapticInvariance := by
  refine ⟨?_, ?_, ?_⟩
  · intro Gamma Lambda hG hL
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold chiBump; simp
    · unfold chiBump; simp
    · unfold chiBump
      have hmem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
      rw [if_pos hmem]
      norm_num
    · intro x
      unfold chiBump
      have hiff : (0 < 1 - x ∧ 1 - x < 1) ↔ (0 < x ∧ x < 1) := by
        constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
      by_cases hx : 0 < x ∧ x < 1
      · rw [if_pos (hiff.mpr hx), if_pos hx]
        congr 2
        have hsq : (2 * (1 - x) - 1) ^ 2 = (2 * x - 1) ^ 2 := by ring
        rw [hsq]
      · rw [if_neg (mt hiff.mp hx), if_neg hx]
    · intro x hx0 hx1
      unfold chiBump
      rw [if_pos ⟨hx0, hx1⟩]
      exact mul_pos hG (Real.exp_pos _)
    · intro x hx0 hx1 hne
      unfold chiBump
      rw [if_pos ⟨hx0, hx1⟩, if_pos (by norm_num : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1)]
      have hden_pos : 0 < 1 - (2 * x - 1) ^ 2 := by nlinarith
      have hsq_pos : 0 < (2 * x - 1) ^ 2 := by
        have h2ne : 2 * x - 1 ≠ 0 := by intro h; apply hne; linarith
        exact sq_pos_of_ne_zero h2ne
      have hden_lt1 : 1 - (2 * x - 1) ^ 2 < 1 := by linarith
      have hdiv_gt : Lambda < Lambda / (1 - (2 * x - 1) ^ 2) := by
        rw [lt_div_iff₀ hden_pos]
        nlinarith
      have hexp_lt : Real.exp (-Lambda / (1 - (2 * x - 1) ^ 2)) <
          Real.exp (-Lambda / (1 - (2 * (1 / 2 : ℝ) - 1) ^ 2)) := by
        apply Real.exp_lt_exp.mpr
        have h1 : (1 - (2 * (1 / 2 : ℝ) - 1) ^ 2) = 1 := by norm_num
        rw [h1, div_one, neg_div]
        linarith
      exact mul_lt_mul_of_pos_left hexp_lt hG
  · intro Tmax lam VT V hT hlam
    have hexp_pos : 0 < Real.exp (-lam * (V - VT)) := Real.exp_pos _
    have hden_gt1 : 1 < 1 + Real.exp (-lam * (V - VT)) := by linarith
    have hden_pos : 0 < 1 + Real.exp (-lam * (V - VT)) := by linarith
    have hden_ne : 1 + Real.exp (-lam * (V - VT)) ≠ 0 := ne_of_gt hden_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold synSigmoid
      exact div_pos hT hden_pos
    · unfold synSigmoid
      exact (div_lt_iff₀ hden_pos).mpr (by nlinarith)
    · unfold synSigmoid synSigmoidDeriv
      have hlin : HasDerivAt (fun x : ℝ => -lam * (x - VT)) (-lam * 1) V :=
        ((hasDerivAt_id V).sub_const VT).const_mul (-lam)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-lam * (x - VT)))
          (Real.exp (-lam * (V - VT)) * (-lam * 1)) V := hlin.exp
      have hadd : HasDerivAt (fun x : ℝ => 1 + Real.exp (-lam * (x - VT)))
          (Real.exp (-lam * (V - VT)) * (-lam * 1)) V := hexp.const_add 1
      have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-lam * (x - VT)))⁻¹)
          (-(Real.exp (-lam * (V - VT)) * (-lam * 1)) / (1 + Real.exp (-lam * (V - VT))) ^ 2) V :=
        hadd.inv hden_ne
      have hmul : HasDerivAt (fun x : ℝ => Tmax * (1 + Real.exp (-lam * (x - VT)))⁻¹)
          (Tmax * (-(Real.exp (-lam * (V - VT)) * (-lam * 1)) /
            (1 + Real.exp (-lam * (V - VT))) ^ 2)) V := hinv.const_mul Tmax
      have hdiv : HasDerivAt (fun x : ℝ => Tmax / (1 + Real.exp (-lam * (x - VT))))
          (Tmax * (-(Real.exp (-lam * (V - VT)) * (-lam * 1)) /
            (1 + Real.exp (-lam * (V - VT))) ^ 2)) V := by
        simpa only [div_eq_mul_inv] using hmul
      convert hdiv using 1
      ring
    · unfold synSigmoidDeriv
      exact div_pos (mul_pos (mul_pos hT hlam) hexp_pos) (sq_pos_of_pos hden_pos)
  · intro ar ad Tmax lam VT V har had hT hlam
    have hS_pos : 0 < synSigmoid Tmax lam VT V := by
      unfold synSigmoid
      exact div_pos hT (by linarith [Real.exp_pos (-lam * (V - VT))])
    have harS_pos : 0 < ar * synSigmoid Tmax lam VT V := mul_pos har hS_pos
    have hsum_pos : 0 < ar * synSigmoid Tmax lam VT V + ad := by linarith
    have hsum_ne : ar * synSigmoid Tmax lam VT V + ad ≠ 0 := ne_of_gt hsum_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold synDrift; linarith
    · unfold synDrift; linarith
    · exact div_pos harS_pos hsum_pos
    · exact (div_lt_one hsum_pos).mpr (by linarith)
    · unfold synDrift
      field_simp [hsum_ne]
      ring
    · intro y hy
      unfold synDrift at hy
      have heq : (ar * synSigmoid Tmax lam VT V + ad) * y = ar * synSigmoid Tmax lam VT V := by
        linarith
      exact eq_div_of_mul_eq hsum_ne (by linarith)

theorem solution_cir_conductance_feller_and_moments :
    TargetCIRConductanceFellerAndMoments := by
  intro J0 Jbar N theta sigmaJ t hJ0 hJbar hN hth hsig ht
  have hN2_pos : 0 < N ^ 2 := sq_pos_of_pos hN
  have hN_ne : N ≠ 0 := ne_of_gt hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hmul : (sigmaJ / N) ^ 2 * N ^ 2 ≤ 2 * theta * (Jbar / N) * N ^ 2 :=
        mul_le_mul_of_nonneg_right h (le_of_lt hN2_pos)
      have hl : (sigmaJ / N) ^ 2 * N ^ 2 = sigmaJ ^ 2 := by field_simp [hN_ne]
      have hr : 2 * theta * (Jbar / N) * N ^ 2 = 2 * N * theta * Jbar := by
        field_simp [hN_ne]
      linarith
    · intro h
      have hdiv : sigmaJ ^ 2 / N ^ 2 ≤ (2 * N * theta * Jbar) / N ^ 2 :=
        div_le_div_of_nonneg_right h (le_of_lt hN2_pos)
      have hl : sigmaJ ^ 2 / N ^ 2 = (sigmaJ / N) ^ 2 := by field_simp [hN_ne]
      have hr : (2 * N * theta * Jbar) / N ^ 2 = 2 * theta * (Jbar / N) := by
        field_simp [hN_ne]
      linarith
  · unfold cirMean
    ring
  · intro htpos
    unfold cirMean
    have hlt1 : Real.exp (-theta * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have ht1 : 0 ≤ J0 * Real.exp (-theta * t) := mul_nonneg hJ0 (le_of_lt (Real.exp_pos _))
    have ht2 : 0 < (Jbar / N) * (1 - Real.exp (-theta * t)) :=
      mul_pos (div_pos hJbar hN) (by linarith)
    linarith
  · unfold cirVar
    have hexp_le : Real.exp (-2 * theta * t) ≤ Real.exp (-theta * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have ht1 : 0 ≤ J0 * (sigmaJ ^ 2 / (N ^ 2 * theta)) *
        (Real.exp (-theta * t) - Real.exp (-2 * theta * t)) :=
      mul_nonneg (mul_nonneg hJ0 (div_nonneg (sq_nonneg sigmaJ) (le_of_lt (mul_pos hN2_pos hth))))
        (by linarith)
    have hN3_pos : 0 < 2 * N ^ 3 * theta := by positivity
    have ht2 : 0 ≤ Jbar * sigmaJ ^ 2 / (2 * N ^ 3 * theta) * (1 - Real.exp (-theta * t)) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hJbar) (sq_nonneg sigmaJ)) (le_of_lt hN3_pos))
        (sq_nonneg _)
    linarith

theorem solution_fhn_monotone_growth_and_h1_h3_audit :
    TargetFHNMonotoneGrowthAndH1H3Audit := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c I Im ar ad Sval Tmax sigExt sigY sigYMax V w y hb hc hI har had hS0 hST hsigY
    unfold fhnInnerDrift fhnMonotoneK
    have hV4 : 0 ≤ V ^ 4 / 3 := by positivity
    have hbw2 : 0 ≤ c * b * w ^ 2 := by positivity
    have hSy2 : 0 ≤ (ar * Sval + ad) * y ^ 2 := by positivity
    have hVw : (c - 1) * V * w ≤ |c - 1| / 2 * (V ^ 2 + w ^ 2) := by
      have h1 : (c - 1) * V * w ≤ |c - 1| * |V * w| := by
        calc (c - 1) * V * w ≤ |(c - 1) * (V * w)| := by
              rw [mul_assoc]; exact le_abs_self _
          _ = |c - 1| * |V * w| := abs_mul _ _
      have h2 : |V * w| ≤ (V ^ 2 + w ^ 2) / 2 := by
        rw [abs_mul]
        have := sq_nonneg (|V| - |w|)
        have hV2 : |V| ^ 2 = V ^ 2 := sq_abs V
        have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
        nlinarith
      have h3 : |c - 1| * |V * w| ≤ |c - 1| * ((V ^ 2 + w ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      linarith
    have hIV : I * V ≤ Im ^ 2 / 2 + V ^ 2 / 2 := by
      have hI2 : I ^ 2 ≤ Im ^ 2 := by
        rw [← sq_abs I]
        exact pow_le_pow_left₀ (abs_nonneg I) hI 2
      nlinarith [sq_nonneg (I - V)]
    have hcaw : c * a * w ≤ (c * a) ^ 2 / 2 + w ^ 2 / 2 := by
      nlinarith [sq_nonneg (c * a - w)]
    have harSy : ar * Sval * y ≤ (ar * Tmax) ^ 2 / 2 + y ^ 2 / 2 := by
      have hS2 : (ar * Sval) ^ 2 ≤ (ar * Tmax) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt har) hS0) (mul_le_mul_of_nonneg_left hST (le_of_lt har)) 2
      nlinarith [sq_nonneg (ar * Sval - y)]
    have hsig2 : sigY ^ 2 ≤ sigYMax ^ 2 := by
      rw [← sq_abs sigY]
      exact pow_le_pow_left₀ (abs_nonneg sigY) hsigY 2
    have hV2nn : 0 ≤ V ^ 2 := sq_nonneg V
    have hw2nn : 0 ≤ w ^ 2 := sq_nonneg w
    have hy2nn : 0 ≤ y ^ 2 := sq_nonneg y
    have hKnonneg_terms :
        0 ≤ |c - 1| / 2 ∧ 0 ≤ Im ^ 2 / 2 ∧ 0 ≤ (c * a) ^ 2 / 2 ∧
        0 ≤ (ar * Tmax) ^ 2 / 2 ∧ 0 ≤ (sigExt ^ 2 + sigYMax ^ 2) / 2 := by
      refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
    nlinarith
  · intro sigmaJ N U K hsig hN hU hK
    set r : ℝ := sigmaJ / (2 * N * K)
    have hr_pos : 0 < r := div_pos hsig (by positivity)
    set J : ℝ := min (U / 2) (r ^ 2)
    have hJ_pos : 0 < J := lt_min (by linarith) (sq_pos_of_pos hr_pos)
    have hJ_lt_U : J < U := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hJ_le_r2 : J ≤ r ^ 2 := min_le_right _ _
    have hsqrt_le : Real.sqrt J ≤ r := by
      calc Real.sqrt J ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hJ_le_r2
        _ = r := Real.sqrt_sq (le_of_lt hr_pos)
    have hsqrt_pos : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ_pos
    refine ⟨J, hJ_pos, hJ_lt_U, ?_⟩
    rw [sub_zero, Real.sqrt_zero, sub_zero, abs_of_pos hJ_pos, abs_of_pos hsqrt_pos]
    have hJ_eq : J = Real.sqrt J * Real.sqrt J := (Real.mul_self_sqrt (le_of_lt hJ_pos)).symm
    have hK_le : K * Real.sqrt J ≤ sigmaJ / (2 * N) := by
      calc K * Real.sqrt J ≤ K * r := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hK)
        _ = sigmaJ / (2 * N) := by
            dsimp only [r]
            have hKne : K ≠ 0 := ne_of_gt hK
            have hNne : N ≠ 0 := ne_of_gt hN
            field_simp [hKne, hNne]
    have hstrict : K * Real.sqrt J < sigmaJ / N := by
      have hpos : 0 < sigmaJ / (2 * N) := div_pos hsig (by linarith)
      have heq : sigmaJ / N = 2 * (sigmaJ / (2 * N)) := by
        have hNne : N ≠ 0 := ne_of_gt hN
        field_simp [hNne]
      linarith
    calc K * J = K * (Real.sqrt J * Real.sqrt J) := by rw [← hJ_eq]
      _ = (K * Real.sqrt J) * Real.sqrt J := by ring
      _ < (sigmaJ / N) * Real.sqrt J := mul_lt_mul_of_pos_right hstrict hsqrt_pos
  · intro Vrev y Ktilde hy hKt
    -- Pick V = |Vrev| + 2 + M and J = M for large M so J^2 (V - Vrev)^2 y^2 > Ktilde (1 + V^2 + J^2)
    set M : ℝ := max 1 (|Vrev| + (3 * Ktilde + 1) / y ^ 2 + 2)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : |Vrev| + (3 * Ktilde + 1) / y ^ 2 + 2 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by linarith
    set V : ℝ := |Vrev| + M
    have hV_pos : 0 < V := by linarith [abs_nonneg Vrev]
    have hVsub : M ≤ V - Vrev := by
      have h1 : Vrev ≤ |Vrev| := le_abs_self Vrev
      linarith
    have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy
    have hterm_pos : 0 < (3 * Ktilde + 1) / y ^ 2 := div_pos (by linarith) hy2_pos
    have hM_ge2 : 2 ≤ M := by linarith [abs_nonneg Vrev]
    have hV_le : V ≤ 2 * M := by linarith
    have h1VJ : 1 + V ^ 2 + M ^ 2 ≤ 6 * M ^ 2 := by nlinarith
    have hM_gt : 6 * Ktilde / y ^ 2 < M ^ 2 := by
      have hlin : (3 * Ktilde + 1) / y ^ 2 < M := by linarith [abs_nonneg Vrev]
      have h2 : 6 * Ktilde / y ^ 2 < 2 * M := by
        have hlt : 6 * Ktilde < 2 * (3 * Ktilde + 1) := by linarith
        have hdiv : 6 * Ktilde / y ^ 2 < (2 * (3 * Ktilde + 1)) / y ^ 2 :=
          div_lt_div_of_pos_right hlt hy2_pos
        have hmul : (2 * (3 * Ktilde + 1)) / y ^ 2 = 2 * ((3 * Ktilde + 1) / y ^ 2) := by ring
        linarith
      nlinarith
    refine ⟨V, M, hV_pos, hM_pos, ?_⟩
    have h6K : 6 * Ktilde < M ^ 2 * y ^ 2 := (div_lt_iff₀ hy2_pos).mp hM_gt
    have hLHS : Ktilde * (1 + V ^ 2 + M ^ 2) ≤ 6 * Ktilde * M ^ 2 := by nlinarith
    have hRHS_lb : M ^ 2 * M ^ 2 * y ^ 2 ≤ (M * (V - Vrev) * y) ^ 2 := by
      have hsq : M ^ 2 ≤ (V - Vrev) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt (sq_pos_of_pos hM_pos))
      have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hy2_pos)
      calc M ^ 2 * M ^ 2 * y ^ 2 ≤ M ^ 2 * (V - Vrev) ^ 2 * y ^ 2 := hmul2
        _ = (M * (V - Vrev) * y) ^ 2 := by ring
    nlinarith [sq_pos_of_pos hM_pos]

end BioProblems.Proofs.MeanFieldHHFHNPropagationAudit
