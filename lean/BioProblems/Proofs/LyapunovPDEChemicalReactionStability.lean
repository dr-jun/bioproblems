import BioProblems.Statements.LyapunovPDEChemicalReactionStability

/-!
# Proofs for Lyapunov Function PDEs Method to the Stability of Some Chemical Reaction Networks

Complete machine-checked Lean 4 proofs for Lu and Gao (2020), arXiv:2005.01146.
-/

namespace BioProblems.LyapunovPDEChemicalReactionStability

theorem solution_lyapunov_pde_dissipation_inequality :
    StatementLyapunovPDEDissipation := by
  intro r R d hR hPDE
  have hterm : ∀ i : Fin r, R i * d i ≤ R i * (Real.exp (d i) - 1) := by
    intro i
    have hexp : d i + 1 ≤ Real.exp (d i) := Real.add_one_le_exp (d i)
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hR i))
  have hsum_zero : (∑ i : Fin r, R i * (Real.exp (d i) - 1)) = 0 := by
    have hneg : (∑ i : Fin r, R i * (Real.exp (d i) - 1)) =
        -(∑ i : Fin r, R i * (1 - Real.exp (d i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hneg, hPDE, neg_zero]
  constructor
  · calc (∑ i : Fin r, R i * d i)
        ≤ ∑ i : Fin r, R i * (Real.exp (d i) - 1) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = 0 := hsum_zero
  · rintro ⟨i0, hi0⟩
    have hstrict : R i0 * d i0 < R i0 * (Real.exp (d i0) - 1) := by
      have hexp := Real.add_one_lt_exp hi0
      exact mul_lt_mul_of_pos_left (by linarith) (hR i0)
    have hlt := Finset.sum_lt_sum (fun i _ => hterm i) ⟨i0, Finset.mem_univ i0, hstrict⟩
    linarith

private lemma pseudoHelmholtzTerm_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ pseudoHelmholtzTerm a b := by
  unfold pseudoHelmholtzTerm
  have hdiv : 0 < a / b := div_pos ha hb
  have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos hdiv
  have hmul : b * Real.log (a / b) ≤ b * (a / b - 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hb)
  have hrew : b * (a / b - 1) = a - b := by
    field_simp [ne_of_gt hb]
  linarith

private lemma pseudoHelmholtzTerm_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pseudoHelmholtzTerm a b = 0 ↔ b = a := by
  constructor
  · intro h0
    by_contra hne
    have hdiv : 0 < a / b := div_pos ha hb
    have hlog_ne : Real.log (a / b) ≠ 0 := by
      intro h
      have h1 : a / b = 1 := by
        calc a / b = Real.exp (Real.log (a / b)) := (Real.exp_log hdiv).symm
          _ = Real.exp 0 := by rw [h]
          _ = 1 := Real.exp_zero
      have hba : a = b := (div_eq_one_iff_eq (ne_of_gt hb)).mp h1
      exact hne hba.symm
    have hlt : Real.log (a / b) + 1 < Real.exp (Real.log (a / b)) := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hdiv] at hlt
    have hmul : b * Real.log (a / b) < b * (a / b - 1) :=
      mul_lt_mul_of_pos_left (by linarith) hb
    have hrew : b * (a / b - 1) = a - b := by
      field_simp [ne_of_gt hb]
    unfold pseudoHelmholtzTerm at h0
    linarith
  · intro hba
    unfold pseudoHelmholtzTerm
    rw [hba, div_self (ne_of_gt ha), Real.log_one]
    ring

theorem solution_cbp_scaling_conjugacy :
    StatementCBPScalingConjugacy := by
  intro n xStar D xTilde hxStar hD hxTilde
  have hterm_nn : ∀ j : Fin n, 0 ≤ pseudoHelmholtzTerm (xStar j) (D j * xTilde j) :=
    fun j => pseudoHelmholtzTerm_nonneg (hxStar j) (mul_pos (hD j) (hxTilde j))
  refine ⟨Finset.sum_nonneg (fun j _ => hterm_nn j), ?_⟩
  unfold scaledLyapunov
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)]
  constructor
  · intro h j
    have h0 := h j (Finset.mem_univ j)
    have heq := (pseudoHelmholtzTerm_eq_zero_iff (hxStar j) (mul_pos (hD j) (hxTilde j))).mp h0
    exact (eq_div_iff (ne_of_gt (hD j))).mpr (by linarith)
  · intro h j _
    refine (pseudoHelmholtzTerm_eq_zero_iff (hxStar j) (mul_pos (hD j) (hxTilde j))).mpr ?_
    rw [h j]
    field_simp [ne_of_gt (hD j)]

theorem solution_example_h1_root_and_local_stability :
    StatementExample1DAndH1Root := by
  constructor
  · intro k1 k2 hk1 hk2
    set xStar := Real.sqrt (k2 / (4 * k1)) with hx_def
    have hx_pos : 0 < xStar := Real.sqrt_pos.mpr (by positivity)
    have hx_sq : xStar ^ 2 = k2 / (4 * k1) := Real.sq_sqrt (by positivity)
    have hdrift0 : cbp1DDrift k1 k2 xStar = 0 := by
      unfold cbp1DDrift
      rw [hx_sq]
      field_simp [ne_of_gt hk1]
      ring
    have hderiv : deriv (cbp1DDrift k1 k2) xStar = -4 * Real.sqrt (k1 * k2) := by
      have hd : HasDerivAt (cbp1DDrift k1 k2) (-8 * k1 * xStar) xStar := by
        unfold cbp1DDrift
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * xStar) xStar := by
          simpa [pow_one] using hasDerivAt_pow 2 xStar
        have h2 := (hasDerivAt_const xStar k2).sub (h1.const_mul (4 * k1))
        change HasDerivAt (fun x : ℝ => k2 - 4 * k1 * x ^ 2) _ xStar at h2
        convert h2 using 1
        ring
      rw [hd.deriv]
      have hmul_rt : 2 * k1 * xStar = Real.sqrt (k1 * k2) := by
        have hnn : 0 ≤ 2 * k1 * xStar := by positivity
        rw [← Real.sqrt_sq hnn]
        congr 1
        calc (2 * k1 * xStar) ^ 2 = 4 * k1 ^ 2 * xStar ^ 2 := by ring
          _ = 4 * k1 ^ 2 * (k2 / (4 * k1)) := by rw [hx_sq]
          _ = k1 * k2 := by field_simp [ne_of_gt hk1]
      linarith
    refine ⟨hx_pos, hdrift0, hderiv, ?_⟩
    rw [hderiv]
    have hrt : 0 < Real.sqrt (k1 * k2) := Real.sqrt_pos.mpr (mul_pos hk1 hk2)
    linarith
  · intro x1 x2 hx1 hx2
    set D := Real.sqrt (1 + 8 * x2 / x1 ^ 2) with hD_def
    have hD_gt : 1 < D := by
      rw [hD_def, ← Real.sqrt_one]
      apply Real.sqrt_lt_sqrt (by norm_num)
      have : 0 < 8 * x2 / x1 ^ 2 := by positivity
      linarith
    have hD_sq : D ^ 2 = 1 + 8 * x2 / x1 ^ 2 := Real.sq_sqrt (by positivity)
    set uStar := (-1 + D) / 2
    have hu_pos : 0 < uStar := by dsimp only [uStar]; linarith
    refine ⟨hu_pos, ?_⟩
    unfold h1Func
    have hu_ne : uStar ≠ 0 := ne_of_gt hu_pos
    have hx1_ne : x1 ≠ 0 := ne_of_gt hx1
    have hquad : uStar ^ 2 + uStar = 2 * x2 / x1 ^ 2 := by
      have h1 : uStar ^ 2 + uStar = (D ^ 2 - 1) / 4 := by
        dsimp only [uStar]; ring
      rw [h1, hD_sq]
      ring
    have hmul : x1 ^ 2 * (uStar ^ 2 + uStar) = 2 * x2 := by
      rw [hquad]
      field_simp [hx1_ne]
    field_simp [hu_ne]
    linarith

theorem solution_compound_cbp_additive_lyapunov :
    StatementCompoundCBPAdditivity := by
  intro m r R d hR hSub
  constructor
  · exact Finset.sum_eq_zero (fun s _ => hSub s)
  · refine Finset.sum_nonpos ?_
    intro s _
    exact (solution_lyapunov_pde_dissipation_inequality (R s) (d s) (hR s) (hSub s)).1

theorem solution_published_errata_l436_and_l163 :
    StatementPublishedErrataL436AndL163 := by
  constructor
  · intro k1 k2 hk1 hk2 hne
    unfold cbp1DDrift
    have hsq : Real.sqrt (k1 / (4 * k2)) ^ 2 = k1 / (4 * k2) := Real.sq_sqrt (by positivity)
    have hval : k2 - 4 * k1 * Real.sqrt (k1 / (4 * k2)) ^ 2 = (k2 ^ 2 - k1 ^ 2) / k2 := by
      rw [hsq]
      field_simp [ne_of_gt hk2]
    refine ⟨hval, ?_⟩
    rw [hval]
    have hnum_ne : k2 ^ 2 - k1 ^ 2 ≠ 0 := by
      intro h0
      have hfac : (k2 - k1) * (k2 + k1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact hne (by linarith)
      · linarith
    exact div_ne_zero hnum_ne (ne_of_gt hk2)
  · intro k mono hmono hk1 hEq
    have h1 : (k - 1) * mono = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hk | hm
    · exact hk1 (by linarith)
    · linarith

end BioProblems.LyapunovPDEChemicalReactionStability
