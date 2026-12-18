import BioProblems.Statements.MorrisLecarOnOffHopfFiring

/-!
# Verified Proofs: Morris-Lecar Subcritical Hopf Bistability, On-Off Firing & Errata Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all six target theorems in
`BioProblems.Statements.MorrisLecarOnOffHopfFiring` for Gu et al. (2015),
*PLoS ONE* 10(4):e0121028 (DOI `10.1371/journal.pone.0121028`).
-/

namespace BioProblems.Proofs.MorrisLecarOnOffHopfFiring

open BioProblems.Statements.MorrisLecarOnOffHopfFiring

private lemma hasDerivAt_tanh_eq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hfn : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
    ext t
    exact Real.tanh_eq_sinh_div_cosh t
  rw [hfn]
  have hcosh_ne : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  refine hdiv.congr_deriv ?_
  dsimp only
  field_simp [hcosh_ne]

private lemma sigmoid_from_exp (z : ℝ) :
    (1 / 2 : ℝ) * (1 + Real.tanh z) = Real.exp z ^ 2 / (1 + Real.exp z ^ 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
  have he_inv : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
  have hsum_ne : Real.exp z + (Real.exp z)⁻¹ ≠ 0 := by positivity
  have hden2 : 1 + Real.exp z ^ 2 ≠ 0 := by positivity
  rw [he_inv]
  field_simp [he, hsum_ne, hden2]
  ring

private lemma sigmoid_from_neg_exp (z : ℝ) :
    (1 / 2 : ℝ) * (1 + Real.tanh z) = 1 / (1 + Real.exp (-2 * z)) := by
  rw [sigmoid_from_exp]
  have h2 : Real.exp (-2 * z) = (Real.exp z ^ 2)⁻¹ := by
    rw [show -2 * z = -(z + z) by ring, Real.exp_neg, Real.exp_add, sq]
  rw [h2]
  have he2 : Real.exp z ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (Real.exp_pos z))
  have hd1 : 1 + Real.exp z ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + (Real.exp z ^ 2)⁻¹ ≠ 0 := by positivity
  field_simp [he2, hd1, hd2]
  ring

private lemma mlMInf_eq_exp (p : MLParams) (V : ℝ) :
    mlMInf p V = Real.exp ((V - p.V1) / p.V2) ^ 2 / (1 + Real.exp ((V - p.V1) / p.V2) ^ 2) :=
  sigmoid_from_exp ((V - p.V1) / p.V2)

private lemma mlMInfDeriv_eq_exp (p : MLParams) (V : ℝ) :
    mlMInfDeriv p V =
      (2 / p.V2) * (Real.exp ((V - p.V1) / p.V2) ^ 2 / (1 + Real.exp ((V - p.V1) / p.V2) ^ 2) ^ 2) := by
  unfold mlMInfDeriv
  rw [mlMInf_eq_exp]
  have hd : 1 + Real.exp ((V - p.V1) / p.V2) ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma mlWInf_eq_exp4 (p : MLParams) (V : ℝ) :
    mlWInf p V = Real.exp ((V - p.V3) / (2 * p.V4)) ^ 4 / (1 + Real.exp ((V - p.V3) / (2 * p.V4)) ^ 4) := by
  unfold mlWInf
  rw [sigmoid_from_exp]
  have hsq : Real.exp ((V - p.V3) / p.V4) = Real.exp ((V - p.V3) / (2 * p.V4)) ^ 2 := by
    have harg : (V - p.V3) / p.V4 = (V - p.V3) / (2 * p.V4) + (V - p.V3) / (2 * p.V4) := by ring
    rw [harg, Real.exp_add, sq]
  rw [hsq]
  ring

private lemma mlWInfDeriv_eq_exp4 (p : MLParams) (V : ℝ) :
    mlWInfDeriv p V =
      (2 / p.V4) *
        (Real.exp ((V - p.V3) / (2 * p.V4)) ^ 4 /
          (1 + Real.exp ((V - p.V3) / (2 * p.V4)) ^ 4) ^ 2) := by
  unfold mlWInfDeriv
  rw [mlWInf_eq_exp4]
  have hd : 1 + Real.exp ((V - p.V3) / (2 * p.V4)) ^ 4 ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma mlInvTauW_eq_exp (p : MLParams) (V : ℝ) :
    mlInvTauW p V =
      (Real.exp ((V - p.V3) / (2 * p.V4)) + (Real.exp ((V - p.V3) / (2 * p.V4)))⁻¹) / 2 := by
  unfold mlInvTauW
  rw [Real.cosh_eq, Real.exp_neg]

private lemma mlMInf_hasDerivAt (p : MLParams) (V : ℝ) :
    HasDerivAt (mlMInf p) (mlMInfDeriv p V) V := by
  unfold mlMInf mlMInfDeriv
  have harg : HasDerivAt (fun x : ℝ => (x - p.V1) / p.V2) (1 / p.V2) V :=
    ((hasDerivAt_id V).sub_const p.V1).div_const p.V2
  have htanh : HasDerivAt (fun x : ℝ => Real.tanh ((x - p.V1) / p.V2))
      ((1 - Real.tanh ((V - p.V1) / p.V2) ^ 2) * (1 / p.V2)) V :=
    (hasDerivAt_tanh_eq _).comp V harg
  have hall := (htanh.const_add (1 : ℝ)).const_mul (1 / 2 : ℝ)
  refine hall.congr_deriv ?_
  unfold mlMInf
  ring

private lemma mlWInf_hasDerivAt (p : MLParams) (V : ℝ) :
    HasDerivAt (mlWInf p) (mlWInfDeriv p V) V := by
  unfold mlWInf mlWInfDeriv
  have harg : HasDerivAt (fun x : ℝ => (x - p.V3) / p.V4) (1 / p.V4) V :=
    ((hasDerivAt_id V).sub_const p.V3).div_const p.V4
  have htanh : HasDerivAt (fun x : ℝ => Real.tanh ((x - p.V3) / p.V4))
      ((1 - Real.tanh ((V - p.V3) / p.V4) ^ 2) * (1 / p.V4)) V :=
    (hasDerivAt_tanh_eq _).comp V harg
  have hall := (htanh.const_add (1 : ℝ)).const_mul (1 / 2 : ℝ)
  refine hall.congr_deriv ?_
  unfold mlWInf
  ring

private lemma mlCurrentSS_hasDerivAt (p : MLParams) (V : ℝ) :
    HasDerivAt (mlCurrentSS p) (mlCurrentSSDeriv p V) V := by
  unfold mlCurrentSS mlCurrentSSDeriv
  have hm := (mlMInf_hasDerivAt p V).const_mul p.gCa
  have hvCa : HasDerivAt (fun x : ℝ => x - p.VCa) 1 V := (hasDerivAt_id V).sub_const p.VCa
  have h1 := hm.mul hvCa
  have hw := (mlWInf_hasDerivAt p V).const_mul p.gK
  have hvK : HasDerivAt (fun x : ℝ => x - p.VK) 1 V := (hasDerivAt_id V).sub_const p.VK
  have h2 := hw.mul hvK
  have h3 : HasDerivAt (fun x : ℝ => p.gL * (x - p.VL)) (p.gL * 1) V :=
    ((hasDerivAt_id V).sub_const p.VL).const_mul p.gL
  have hall := (h1.add h2).add h3
  refine hall.congr_deriv ?_
  ring

private lemma mlDet_eq_currentDeriv (p : MLParams) (V : ℝ) :
    mlDet p V = (p.phi * mlInvTauW p V / p.C) * mlCurrentSSDeriv p V := by
  unfold mlDet mlJacobian mlCurrentSSDeriv
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma mlTrace_eq (p : MLParams) (V : ℝ) :
    mlTrace p V =
      (-p.gCa * mlMInfDeriv p V * (V - p.VCa) - p.gCa * mlMInf p V - p.gK * mlWInf p V - p.gL) / p.C -
        p.phi * mlInvTauW p V := by
  unfold mlTrace Matrix.trace Matrix.diag mlJacobian
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma exp_bound_6 (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)| ≤
      |x| ^ 6 * (7 / 4320) := by
  have hb := Real.exp_bound hx (by decide : 0 < 6)
  have hsum : (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    ring
  have hconst : ((Nat.succ 6 : ℕ) : ℝ) / ((Nat.factorial 6 : ℝ) * (6 : ℕ)) = 7 / 4320 := by
    simp only [Nat.factorial]
    norm_num
  rw [hsum, hconst] at hb
  exact hb

private lemma exp_sq_from_half (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

private lemma exp_lower_cube (t : ℝ) (ht : 0 ≤ t) : t ^ 3 / 6 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 4
  have hsum : (∑ i ∈ Finset.range 4, t ^ i / (i.factorial : ℝ)) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    ring
  rw [hsum] at h
  have h0 : 0 ≤ 1 + t + t ^ 2 / 2 := by positivity
  linarith

private lemma exp_lower_sq (t : ℝ) (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  have hsum : (∑ i ∈ Finset.range 3, t ^ i / (i.factorial : ℝ)) = 1 + t + t ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    ring
  rw [hsum] at h
  linarith

private lemma mlMInf_bounds (p : MLParams) (V : ℝ) : 0 < mlMInf p V ∧ mlMInf p V < 1 := by
  unfold mlMInf
  have ht := abs_lt.mp (Real.abs_tanh_lt_one ((V - p.V1) / p.V2))
  exact ⟨by linarith, by linarith⟩

private lemma mlWInf_bounds (p : MLParams) (V : ℝ) : 0 < mlWInf p V ∧ mlWInf p V < 1 := by
  unfold mlWInf
  have ht := abs_lt.mp (Real.abs_tanh_lt_one ((V - p.V3) / p.V4))
  exact ⟨by linarith, by linarith⟩

/-- Theorem 1: Morris-Lecar gating kinetics, invariant strip `w ∈ (0, 1)`, and exact equilibrium
    determinant-nullcline identity `det(J(V)) = (ϕ / (C τ_w(V))) I_ss'(V)`. -/
theorem solution_morris_lecar_gating_and_invariant_strip :
    TargetMorrisLecarGatingAndInvariantStrip := by
  refine ⟨?_, ?_⟩
  · intro p V hV2 hV4 hphi _hC
    have hm := mlMInf_bounds p V
    have hw := mlWInf_bounds p V
    have hcosh_ge : 1 ≤ Real.cosh ((V - p.V3) / (2 * p.V4)) := Real.one_le_cosh _
    have hcosh_pos : 0 < Real.cosh ((V - p.V3) / (2 * p.V4)) := lt_of_lt_of_le zero_lt_one hcosh_ge
    refine ⟨hm.1, hm.2, ?_, hw.1, hw.2, ?_, ?_, ?_, ?_,
      mlMInf_hasDerivAt p V, ?_, mlWInf_hasDerivAt p V, ?_, ?_, ?_⟩
    · unfold mlMInf; simp
    · unfold mlWInf; simp
    · unfold mlTauW; exact one_div_pos.mpr hcosh_pos
    · unfold mlTauW; exact (div_le_one hcosh_pos).mpr hcosh_ge
    · unfold mlTauW; simp
    · unfold mlMInfDeriv
      have h1 : 0 < 2 / p.V2 := div_pos (by norm_num) hV2
      have h2 : 0 < 1 - mlMInf p V := by linarith [hm.2]
      exact mul_pos (mul_pos h1 hm.1) h2
    · unfold mlWInfDeriv
      have h1 : 0 < 2 / p.V4 := div_pos (by norm_num) hV4
      have h2 : 0 < 1 - mlWInf p V := by linarith [hw.2]
      exact mul_pos (mul_pos h1 hw.1) h2
    · unfold mlF2 mlInvTauW
      have hsub : 0 < mlWInf p V - 0 := by linarith [hw.1]
      exact mul_pos (mul_pos hphi hsub) hcosh_pos
    · unfold mlF2 mlInvTauW
      have hsub : mlWInf p V - 1 < 0 := by linarith [hw.2]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hphi hsub) hcosh_pos
  · intro p V _hV2 _hV4 hphi hC
    have hinv_pos : 0 < mlInvTauW p V := Real.cosh_pos _
    have hpref_pos : 0 < p.phi * mlInvTauW p V / p.C := div_pos (mul_pos hphi hinv_pos) hC
    have hdet := mlDet_eq_currentDeriv p V
    refine ⟨mlCurrentSS_hasDerivAt p V, ?_, ?_, hdet, ?_, ?_⟩
    · unfold mlF1 mlCurrentSS
      have hC_ne : p.C ≠ 0 := ne_of_gt hC
      field_simp [hC_ne]
      ring
    · unfold mlF2
      ring
    · rw [hdet]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (ne_of_gt hpref_pos),
        fun h => by rw [h, mul_zero]⟩
    · rw [hdet]
      exact ⟨fun h => pos_of_mul_pos_right h (le_of_lt hpref_pos),
        fun h => mul_pos hpref_pos h⟩

/-! ### Helper exponential brackets for Gu et al. (2015) Hopf bifurcation localization -/

private lemma exp_bracket_m25p5 :
    (2589 / 10000 : ℝ) < Real.exp ((-51 / 2 + 6 / 5) / 18) ∧
    Real.exp ((-51 / 2 + 6 / 5) / 18) < 2594 / 10000 ∧
    (6323 / 10000 : ℝ) < Real.exp ((-51 / 2 - 2) / 60) ∧
    Real.exp ((-51 / 2 - 2) / 60) < 6324 / 10000 := by
  have h1 := exp_bound_6 (-27 / 40) (by norm_num)
  have h1b := abs_le.mp h1
  have h1lo : (50888 / 100000 : ℝ) < Real.exp (-27 / 40) := by norm_num at h1b; linarith
  have h1hi : Real.exp (-27 / 40) < 50920 / 100000 := by norm_num at h1b; linarith
  have hsq1 : Real.exp ((-51 / 2 + 6 / 5) / 18) = Real.exp (-27 / 40) ^ 2 := by
    have : ((-51 / 2 + 6 / 5) / 18 : ℝ) = 2 * (-27 / 40) := by norm_num
    rw [this, exp_sq_from_half]
  have h3 := exp_bound_6 (-11 / 24) (by norm_num)
  have h3b := abs_le.mp h3
  have harg3 : ((-51 / 2 - 2) / 60 : ℝ) = -11 / 24 := by norm_num
  rw [hsq1, harg3]
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · norm_num at h3b; linarith
  · norm_num at h3b; linarith

private lemma exp_bracket_m25p2 :
    (2633 / 10000 : ℝ) < Real.exp ((-126 / 5 + 6 / 5) / 18) ∧
    Real.exp ((-126 / 5 + 6 / 5) / 18) < 2637 / 10000 ∧
    (6354 / 10000 : ℝ) < Real.exp ((-126 / 5 - 2) / 60) ∧
    Real.exp ((-126 / 5 - 2) / 60) < 63552 / 100000 := by
  have h1 := exp_bound_6 (-2 / 3) (by norm_num)
  have h1b := abs_le.mp h1
  have h1lo : (51316 / 100000 : ℝ) < Real.exp (-2 / 3) := by norm_num at h1b; linarith
  have h1hi : Real.exp (-2 / 3) < 51346 / 100000 := by norm_num at h1b; linarith
  have hsq1 : Real.exp ((-126 / 5 + 6 / 5) / 18) = Real.exp (-2 / 3) ^ 2 := by
    have : ((-126 / 5 + 6 / 5) / 18 : ℝ) = 2 * (-2 / 3) := by norm_num
    rw [this, exp_sq_from_half]
  have h3 := exp_bound_6 (-34 / 75) (by norm_num)
  have h3b := abs_le.mp h3
  have harg3 : ((-126 / 5 - 2) / 60 : ℝ) = -34 / 75 := by norm_num
  rw [hsq1, harg3]
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · norm_num at h3b; linarith
  · norm_num at h3b; linarith

private lemma exp_bracket_7 :
    (157 / 100 : ℝ) < Real.exp ((7 + 6 / 5) / 18) ∧
    Real.exp ((7 + 6 / 5) / 18) < 158 / 100 ∧
    (108 / 100 : ℝ) < Real.exp ((7 - 2) / 60) ∧
    Real.exp ((7 - 2) / 60) < 109 / 100 := by
  have h1 := exp_bound_6 (41 / 180) (by norm_num)
  have h1b := abs_le.mp h1
  have h1lo : (1255 / 1000 : ℝ) < Real.exp (41 / 180) := by norm_num at h1b; linarith
  have h1hi : Real.exp (41 / 180) < 1256 / 1000 := by norm_num at h1b; linarith
  have hsq1 : Real.exp ((7 + 6 / 5) / 18) = Real.exp (41 / 180) ^ 2 := by
    have : ((7 + 6 / 5) / 18 : ℝ) = 2 * (41 / 180) := by norm_num
    rw [this, exp_sq_from_half]
  have h3 := exp_bound_6 (1 / 12) (by norm_num)
  have h3b := abs_le.mp h3
  have harg3 : ((7 - 2) / 60 : ℝ) = 1 / 12 := by norm_num
  rw [hsq1, harg3]
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · norm_num at h3b; linarith
  · norm_num at h3b; linarith

private lemma exp_bracket_8 :
    (166 / 100 : ℝ) < Real.exp ((8 + 6 / 5) / 18) ∧
    Real.exp ((8 + 6 / 5) / 18) < 167 / 100 ∧
    (110 / 100 : ℝ) < Real.exp ((8 - 2) / 60) ∧
    Real.exp ((8 - 2) / 60) < 111 / 100 := by
  have h1 := exp_bound_6 (23 / 90) (by norm_num)
  have h1b := abs_le.mp h1
  have h1lo : (1291 / 1000 : ℝ) < Real.exp (23 / 90) := by norm_num at h1b; linarith
  have h1hi : Real.exp (23 / 90) < 1292 / 1000 := by norm_num at h1b; linarith
  have hsq1 : Real.exp ((8 + 6 / 5) / 18) = Real.exp (23 / 90) ^ 2 := by
    have : ((8 + 6 / 5) / 18 : ℝ) = 2 * (23 / 90) := by norm_num
    rw [this, exp_sq_from_half]
  have h3 := exp_bound_6 (1 / 10) (by norm_num)
  have h3b := abs_le.mp h3
  have harg3 : ((8 - 2) / 60 : ℝ) = 1 / 10 := by norm_num
  rw [hsq1, harg3]
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · norm_num at h3b; linarith
  · norm_num at h3b; linarith

private lemma hopf_tr_neg_m25p5 : mlTrace (hopfParams (-84)) (-51 / 2) < 0 := by
  rw [mlTrace_eq, mlMInf_eq_exp, mlMInfDeriv_eq_exp, mlWInf_eq_exp4, mlInvTauW_eq_exp]
  dsimp only [hopfParams]
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := exp_bracket_m25p5
  have harg1 : (-51 / 2 - (-6 / 5 : ℝ)) / 18 = (-51 / 2 + 6 / 5) / 18 := by ring
  have harg2 : (-51 / 2 - (2 : ℝ)) / (2 * 30) = (-51 / 2 - 2) / 60 := by ring
  rw [harg1, harg2]
  set a := Real.exp ((-51 / 2 + 6 / 5) / 18)
  set b := Real.exp ((-51 / 2 - 2) / 60)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hm_lo : (628 / 10000 : ℝ) < a ^ 2 / (1 + a ^ 2) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)]
    nlinarith
  have hdm_hi : a ^ 2 / (1 + a ^ 2) ^ 2 < 592 / 10000 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (1 + a ^ 2) ^ 2)]
    have ha2_lo : (2589 / 10000 : ℝ) ^ 2 < a ^ 2 := by nlinarith
    have ha2_hi : a ^ 2 < (2594 / 10000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hw_lo : (1378 / 10000 : ℝ) < b ^ 4 / (1 + b ^ 4) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]
    have hb4 : (6323 / 10000 : ℝ) ^ 4 < b ^ 4 := by
      have hb2 : (6323 / 10000 : ℝ) ^ 2 < b ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hch_lo : (1106 / 1000 : ℝ) < (b + b⁻¹) / 2 := by
    have hmul : (1106 / 1000 : ℝ) * 2 * b < (b + b⁻¹) * b := by
      rw [add_mul, inv_mul_cancel₀ (ne_of_gt hb_pos)]
      nlinarith
    have h2 : (1106 / 1000 : ℝ) * 2 < b + b⁻¹ := lt_of_mul_lt_mul_right hmul (le_of_lt hb_pos)
    linarith
  linarith

private lemma hopf_tr_pos_m25p2 : 0 < mlTrace (hopfParams (-84)) (-126 / 5) := by
  rw [mlTrace_eq, mlMInf_eq_exp, mlMInfDeriv_eq_exp, mlWInf_eq_exp4, mlInvTauW_eq_exp]
  dsimp only [hopfParams]
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := exp_bracket_m25p2
  have harg1 : (-126 / 5 - (-6 / 5 : ℝ)) / 18 = (-126 / 5 + 6 / 5) / 18 := by ring
  have harg2 : (-126 / 5 - (2 : ℝ)) / (2 * 30) = (-126 / 5 - 2) / 60 := by ring
  rw [harg1, harg2]
  set a := Real.exp ((-126 / 5 + 6 / 5) / 18)
  set b := Real.exp ((-126 / 5 - 2) / 60)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hm_hi : a ^ 2 / (1 + a ^ 2) < 6502 / 100000 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)]
    nlinarith
  have hdm_lo : (6060 / 100000 : ℝ) < a ^ 2 / (1 + a ^ 2) ^ 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (1 + a ^ 2) ^ 2)]
    have ha2_lo : (2633 / 10000 : ℝ) ^ 2 < a ^ 2 := by nlinarith
    have ha2_hi : a ^ 2 < (2637 / 10000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hw_hi : b ^ 4 / (1 + b ^ 4) < 1403 / 10000 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]
    have hb2 : b ^ 2 < (63552 / 100000 : ℝ) ^ 2 := by nlinarith
    have hb4 : b ^ 4 < (63552 / 100000 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hch_hi : (b + b⁻¹) / 2 < 11047 / 10000 := by
    have hmul : (b + b⁻¹) * b < (11047 / 10000 : ℝ) * 2 * b := by
      rw [add_mul, inv_mul_cancel₀ (ne_of_gt hb_pos)]
      nlinarith
    have h2 : b + b⁻¹ < (11047 / 10000 : ℝ) * 2 := lt_of_mul_lt_mul_right hmul (le_of_lt hb_pos)
    linarith
  linarith

private lemma hopf_tr_pos_7 : 0 < mlTrace (hopfParams (-84)) 7 := by
  rw [mlTrace_eq, mlMInf_eq_exp, mlMInfDeriv_eq_exp, mlWInf_eq_exp4, mlInvTauW_eq_exp]
  dsimp only [hopfParams]
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := exp_bracket_7
  have harg1 : (7 - (-6 / 5 : ℝ)) / 18 = (7 + 6 / 5) / 18 := by ring
  have harg2 : (7 - (2 : ℝ)) / (2 * 30) = (7 - 2) / 60 := by ring
  rw [harg1, harg2]
  set a := Real.exp ((7 + 6 / 5) / 18)
  set b := Real.exp ((7 - 2) / 60)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hm_hi : a ^ 2 / (1 + a ^ 2) < 715 / 1000 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)]
    nlinarith
  have hdm_lo : (204 / 1000 : ℝ) < a ^ 2 / (1 + a ^ 2) ^ 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (1 + a ^ 2) ^ 2)]
    have ha2_lo : (157 / 100 : ℝ) ^ 2 < a ^ 2 := by nlinarith
    have ha2_hi : a ^ 2 < (158 / 100 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hw_hi : b ^ 4 / (1 + b ^ 4) < 586 / 1000 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]
    have hb2 : b ^ 2 < (109 / 100 : ℝ) ^ 2 := by nlinarith
    have hb4 : b ^ 4 < (109 / 100 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hch_hi : (b + b⁻¹) / 2 < 101 / 100 := by
    have hmul : (b + b⁻¹) * b < (101 / 100 : ℝ) * 2 * b := by
      rw [add_mul, inv_mul_cancel₀ (ne_of_gt hb_pos)]
      nlinarith
    have h2 : b + b⁻¹ < (101 / 100 : ℝ) * 2 := lt_of_mul_lt_mul_right hmul (le_of_lt hb_pos)
    linarith
  linarith

private lemma hopf_tr_neg_8 : mlTrace (hopfParams (-84)) 8 < 0 := by
  rw [mlTrace_eq, mlMInf_eq_exp, mlMInfDeriv_eq_exp, mlWInf_eq_exp4, mlInvTauW_eq_exp]
  dsimp only [hopfParams]
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := exp_bracket_8
  have harg1 : (8 - (-6 / 5 : ℝ)) / 18 = (8 + 6 / 5) / 18 := by ring
  have harg2 : (8 - (2 : ℝ)) / (2 * 30) = (8 - 2) / 60 := by ring
  rw [harg1, harg2]
  set a := Real.exp ((8 + 6 / 5) / 18)
  set b := Real.exp ((8 - 2) / 60)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hm_lo : (733 / 1000 : ℝ) < a ^ 2 / (1 + a ^ 2) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)]
    nlinarith
  have hdm_hi : a ^ 2 / (1 + a ^ 2) ^ 2 < 196 / 1000 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (1 + a ^ 2) ^ 2)]
    have ha2_lo : (166 / 100 : ℝ) ^ 2 < a ^ 2 := by nlinarith
    have ha2_hi : a ^ 2 < (167 / 100 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hw_lo : (594 / 1000 : ℝ) < b ^ 4 / (1 + b ^ 4) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]
    have hb2 : (110 / 100 : ℝ) ^ 2 < b ^ 2 := by nlinarith
    have hb4 : (110 / 100 : ℝ) ^ 4 < b ^ 4 := by nlinarith
    nlinarith
  have hch_lo : (1 : ℝ) ≤ (b + b⁻¹) / 2 := by
    have hmul : (1 : ℝ) * 2 * b ≤ (b + b⁻¹) * b := by
      rw [add_mul, inv_mul_cancel₀ (ne_of_gt hb_pos)]
      nlinarith [sq_nonneg (b - 1)]
    have h2 : (2 : ℝ) ≤ b + b⁻¹ := le_of_mul_le_mul_right (by linarith) hb_pos
    linarith
  linarith

private lemma hopf_dI_pos_on_lower (V VK : ℝ) (hV1 : -51 / 2 ≤ V) (hV2 : V ≤ -126 / 5)
    (hVK : VK ≤ -805 / 10) :
    0 < mlCurrentSSDeriv (hopfParams VK) V := by
  unfold mlCurrentSSDeriv
  rw [mlMInf_eq_exp, mlMInfDeriv_eq_exp, mlWInf_eq_exp4, mlWInfDeriv_eq_exp4]
  dsimp only [hopfParams]
  obtain ⟨ha1_lo, _, hb1_lo, _⟩ := exp_bracket_m25p5
  obtain ⟨_, ha2_hi, _, hb2_hi⟩ := exp_bracket_m25p2
  set a := Real.exp ((V - -6 / 5) / 18)
  set b := Real.exp ((V - 2) / (2 * 30))
  have ha_lo : (2589 / 10000 : ℝ) < a := lt_of_lt_of_le ha1_lo (Real.exp_le_exp.mpr (by linarith))
  have ha_hi : a < 2637 / 10000 := lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) ha2_hi
  have hb_lo : (6323 / 10000 : ℝ) < b := lt_of_lt_of_le hb1_lo (Real.exp_le_exp.mpr (by linarith))
  have hb_hi : b < 63552 / 100000 := lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hb2_hi
  have hdm_hi : a ^ 2 / (1 + a ^ 2) ^ 2 < 61 / 1000 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (1 + a ^ 2) ^ 2)]
    have ha2_hi : a ^ 2 < (2637 / 10000 : ℝ) ^ 2 := by nlinarith
    have ha2_lo : (2589 / 10000 : ℝ) ^ 2 < a ^ 2 := by nlinarith
    nlinarith
  have hdw_lo : (118 / 1000 : ℝ) < b ^ 4 / (1 + b ^ 4) ^ 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (1 + b ^ 4) ^ 2)]
    have hb2_lo : (6323 / 10000 : ℝ) ^ 2 < b ^ 2 := by nlinarith
    have hb2_hi : b ^ 2 < (63552 / 100000 : ℝ) ^ 2 := by nlinarith
    have hb4_lo : (6323 / 10000 : ℝ) ^ 4 < b ^ 4 := by nlinarith
    have hb4_hi : b ^ 4 < (63552 / 100000 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hm_pos : 0 < a ^ 2 / (1 + a ^ 2) := by positivity
  have hw_pos : 0 < b ^ 4 / (1 + b ^ 4) := by positivity
  have hca_term : -44 / 10 < 22 / 5 * (2 / 18 * (a ^ 2 / (1 + a ^ 2) ^ 2)) * (V - 120) := by
    have hV120 : -1455 / 10 ≤ V - 120 := by linarith
    have hdm_pos : 0 < a ^ 2 / (1 + a ^ 2) ^ 2 := by positivity
    nlinarith
  have hk_term : 34 / 10 < 8 * (2 / 30 * (b ^ 4 / (1 + b ^ 4) ^ 2)) * (V - VK) := by
    have hVK_diff : 55 ≤ V - VK := by linarith
    nlinarith
  linarith

private lemma hopf_dI_pos_on_upper (V : ℝ) (hV1 : 7 ≤ V) (hV2 : V ≤ 8) :
    0 < mlCurrentSSDeriv (hopfParams (-84)) V := by
  unfold mlCurrentSSDeriv
  rw [mlMInf_eq_exp, mlMInfDeriv_eq_exp, mlWInf_eq_exp4, mlWInfDeriv_eq_exp4]
  dsimp only [hopfParams]
  obtain ⟨ha1_lo, _, hb1_lo, _⟩ := exp_bracket_7
  obtain ⟨_, ha2_hi, _, hb2_hi⟩ := exp_bracket_8
  set a := Real.exp ((V - -6 / 5) / 18)
  set b := Real.exp ((V - 2) / (2 * 30))
  have ha_lo : (157 / 100 : ℝ) < a := lt_of_lt_of_le ha1_lo (Real.exp_le_exp.mpr (by linarith))
  have ha_hi : a < 167 / 100 := lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) ha2_hi
  have hb_lo : (108 / 100 : ℝ) < b := lt_of_lt_of_le hb1_lo (Real.exp_le_exp.mpr (by linarith))
  have hb_hi : b < 111 / 100 := lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hb2_hi
  have hdm_hi : a ^ 2 / (1 + a ^ 2) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 + a ^ 2) ^ 2)]
    nlinarith [sq_nonneg (a ^ 2 - 1)]
  have hdw_lo : (21 / 100 : ℝ) < b ^ 4 / (1 + b ^ 4) ^ 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (1 + b ^ 4) ^ 2)]
    have hb2_lo : (108 / 100 : ℝ) ^ 2 < b ^ 2 := by nlinarith
    have hb2_hi : b ^ 2 < (111 / 100 : ℝ) ^ 2 := by nlinarith
    have hb4_lo : (108 / 100 : ℝ) ^ 4 < b ^ 4 := by nlinarith
    have hb4_hi : b ^ 4 < (111 / 100 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hm_lo : (7 / 10 : ℝ) < a ^ 2 / (1 + a ^ 2) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)]
    nlinarith
  have hw_lo : (5 / 10 : ℝ) < b ^ 4 / (1 + b ^ 4) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]
    have hb2_lo : (108 / 100 : ℝ) ^ 2 < b ^ 2 := by nlinarith
    have hb4_lo : (108 / 100 : ℝ) ^ 4 < b ^ 4 := by nlinarith
    nlinarith
  have hca_term : -14 < 22 / 5 * (2 / 18 * (a ^ 2 / (1 + a ^ 2) ^ 2)) * (V - 120) := by
    have hV120 : -113 ≤ V - 120 := by linarith
    have hdm_pos : 0 < a ^ 2 / (1 + a ^ 2) ^ 2 := by positivity
    nlinarith
  have hk_term : 10 < 8 * (2 / 30 * (b ^ 4 / (1 + b ^ 4) ^ 2)) * (V - -84) := by
    have hV84 : 91 ≤ V - -84 := by linarith
    nlinarith
  linarith

private lemma hopf_I_bounds_lower (V : ℝ) (hV1 : -51 / 2 ≤ V) (hV2 : V ≤ -126 / 5) :
    93 < mlCurrentSS (hopfParams (-84)) V ∧ mlCurrentSS (hopfParams (-84)) V < 942 / 10 := by
  have hmono : MonotoneOn (mlCurrentSS (hopfParams (-84))) (Set.Icc (-51 / 2) (-126 / 5)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (mlCurrentSS_hasDerivAt (hopfParams (-84)) x).continuousAt).continuousOn
    · intro x _
      exact (mlCurrentSS_hasDerivAt (hopfParams (-84)) x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(mlCurrentSS_hasDerivAt (hopfParams (-84)) x).deriv]
      exact le_of_lt (hopf_dI_pos_on_lower x (-84) (le_of_lt hx.1) (le_of_lt hx.2) (by norm_num))
  have hlo : 93 < mlCurrentSS (hopfParams (-84)) (-51 / 2) := by
    unfold mlCurrentSS
    rw [mlMInf_eq_exp, mlWInf_eq_exp4]
    dsimp only [hopfParams]
    obtain ⟨_, ha_hi, hb_lo, _⟩ := exp_bracket_m25p5
    have harg1 : (-51 / 2 - (-6 / 5 : ℝ)) / 18 = (-51 / 2 + 6 / 5) / 18 := by ring
    have harg2 : (-51 / 2 - (2 : ℝ)) / (2 * 30) = (-51 / 2 - 2) / 60 := by ring
    rw [harg1, harg2]
    set a := Real.exp ((-51 / 2 + 6 / 5) / 18)
    set b := Real.exp ((-51 / 2 - 2) / 60)
    have ha_pos : 0 < a := Real.exp_pos _
    have hm_hi : a ^ 2 / (1 + a ^ 2) < 6305 / 100000 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)]
      nlinarith
    have hw_lo : (1378 / 10000 : ℝ) < b ^ 4 / (1 + b ^ 4) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]
      have hb2 : (6323 / 10000 : ℝ) ^ 2 < b ^ 2 := by nlinarith
      have hb4 : (6323 / 10000 : ℝ) ^ 4 < b ^ 4 := by nlinarith
      nlinarith
    linarith
  have hhi : mlCurrentSS (hopfParams (-84)) (-126 / 5) < 942 / 10 := by
    unfold mlCurrentSS
    rw [mlMInf_eq_exp, mlWInf_eq_exp4]
    dsimp only [hopfParams]
    obtain ⟨ha_lo, _, _, hb_hi⟩ := exp_bracket_m25p2
    have harg1 : (-126 / 5 - (-6 / 5 : ℝ)) / 18 = (-126 / 5 + 6 / 5) / 18 := by ring
    have harg2 : (-126 / 5 - (2 : ℝ)) / (2 * 30) = (-126 / 5 - 2) / 60 := by ring
    rw [harg1, harg2]
    set a := Real.exp ((-126 / 5 + 6 / 5) / 18)
    set b := Real.exp ((-126 / 5 - 2) / 60)
    have hm_lo : (648 / 10000 : ℝ) < a ^ 2 / (1 + a ^ 2) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)]
      nlinarith
    have hw_hi : b ^ 4 / (1 + b ^ 4) < 1403 / 10000 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]
      have hb2 : b ^ 2 < (63552 / 100000 : ℝ) ^ 2 := by nlinarith
      have hb4 : b ^ 4 < (63552 / 100000 : ℝ) ^ 4 := by nlinarith
      nlinarith
    linarith
  exact ⟨lt_of_lt_of_le hlo (hmono ⟨le_rfl, by norm_num⟩ ⟨hV1, hV2⟩ hV1),
    lt_of_le_of_lt (hmono ⟨hV1, hV2⟩ ⟨by norm_num, le_rfl⟩ hV2) hhi⟩

private lemma continuous_mlTrace (p : MLParams) : Continuous (mlTrace p) := by
  have hrew : mlTrace p = fun V =>
      (-p.gCa * mlMInfDeriv p V * (V - p.VCa) - p.gCa * mlMInf p V - p.gK * mlWInf p V - p.gL) / p.C -
        p.phi * mlInvTauW p V := by
    ext V; exact mlTrace_eq p V
  rw [hrew]
  unfold mlMInfDeriv mlMInf mlWInf mlInvTauW
  have htanh_cont : Continuous Real.tanh :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh_eq x).continuousAt
  fun_prop

/-- Theorem 2: Exact `V_K`-`I` Hopf voltage invariance, affine-linear duality curve, tight IVT
    localization of Gu et al.'s subcritical Hopf bifurcations (Fig. 9a & 9b), and 2D Hopf
    eigenvalue characterization. -/
theorem solution_hopf_voltage_invariance_and_linear_duality :
    TargetHopfVoltageInvarianceAndLinearDuality := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact V_K-I trace invariance and affine-linear duality
    intro VK1 VK2 V
    constructor
    · rw [mlTrace_eq, mlTrace_eq]
      unfold mlMInfDeriv mlMInf mlWInf mlInvTauW hopfParams
      rfl
    · unfold mlCurrentSS mlMInf mlWInf hopfParams
      ring
  · -- Part 2: Lower subcritical Hopf localization in (-25.5, -25.2) + V_K^HB duality
    have hcont : ContinuousOn (mlTrace (hopfParams (-84))) (Set.Icc (-51 / 2) (-126 / 5)) :=
      (continuous_mlTrace (hopfParams (-84))).continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (mlTrace (hopfParams (-84)) (-51 / 2))
        (mlTrace (hopfParams (-84)) (-126 / 5)) :=
      ⟨le_of_lt hopf_tr_neg_m25p5, le_of_lt hopf_tr_pos_m25p2⟩
    obtain ⟨Vhb1, hV_icc, htr0⟩ := intermediate_value_Icc (by norm_num) hcont hmem
    have hV_gt : -51 / 2 < Vhb1 := by
      rcases lt_or_eq_of_le hV_icc.1 with h | rfl
      · exact h
      · exfalso; linarith [hopf_tr_neg_m25p5]
    have hV_lt : Vhb1 < -126 / 5 := by
      rcases lt_or_eq_of_le hV_icc.2 with h | rfl
      · exact h
      · exfalso; linarith [hopf_tr_pos_m25p2]
    have hdet_pos : 0 < mlDet (hopfParams (-84)) Vhb1 := by
      rw [mlDet_eq_currentDeriv]
      have hpref : 0 < (hopfParams (-84)).phi * mlInvTauW (hopfParams (-84)) Vhb1 / (hopfParams (-84)).C := by
        dsimp only [hopfParams]
        exact div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num)
      exact mul_pos hpref (hopf_dI_pos_on_lower Vhb1 (-84) hV_icc.1 hV_icc.2 (by norm_num))
    obtain ⟨hI_lo, hI_hi⟩ := hopf_I_bounds_lower Vhb1 hV_icc.1 hV_icc.2
    -- Construct exact dual VKhb solving I_ss(Vhb1, VKhb) = 90.7
    have hw_pos : 0 < mlWInf (hopfParams (-84)) Vhb1 := (mlWInf_bounds _ _).1
    have h8w_pos : 0 < 8 * mlWInf (hopfParams (-84)) Vhb1 := by linarith
    let VKhb : ℝ := -84 + (mlCurrentSS (hopfParams (-84)) Vhb1 - 907 / 10) /
      (8 * mlWInf (hopfParams (-84)) Vhb1)
    have hw_bounds : (1378 / 10000 : ℝ) < mlWInf (hopfParams (-84)) Vhb1 ∧
        mlWInf (hopfParams (-84)) Vhb1 < 1403 / 10000 := by
      rw [mlWInf_eq_exp4]
      dsimp only [hopfParams]
      obtain ⟨_, _, hb1_lo, _⟩ := exp_bracket_m25p5
      obtain ⟨_, _, _, hb2_hi⟩ := exp_bracket_m25p2
      set b := Real.exp ((Vhb1 - 2) / (2 * 30))
      have hb_lo : (6323 / 10000 : ℝ) < b := lt_of_lt_of_le hb1_lo (Real.exp_le_exp.mpr (by linarith))
      have hb_hi : b < 63552 / 100000 := lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hb2_hi
      have hb2_lo : (6323 / 10000 : ℝ) ^ 2 < b ^ 2 := by nlinarith
      have hb2_hi : b ^ 2 < (63552 / 100000 : ℝ) ^ 2 := by nlinarith
      have hb4_lo : (6323 / 10000 : ℝ) ^ 4 < b ^ 4 := by nlinarith
      have hb4_hi : b ^ 4 < (63552 / 100000 : ℝ) ^ 4 := by nlinarith
      constructor
      · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]; nlinarith
      · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 4)]; nlinarith
    have hVK_lo : -82 < VKhb := by
      dsimp only [VKhb]
      have hdiv : 2 < (mlCurrentSS (hopfParams (-84)) Vhb1 - 907 / 10) /
          (8 * mlWInf (hopfParams (-84)) Vhb1) := by
        rw [lt_div_iff₀ h8w_pos]
        nlinarith [hw_bounds.2]
      linarith
    have hVK_hi : VKhb < -805 / 10 := by
      dsimp only [VKhb]
      have hdiv : (mlCurrentSS (hopfParams (-84)) Vhb1 - 907 / 10) /
          (8 * mlWInf (hopfParams (-84)) Vhb1) < 35 / 10 := by
        rw [div_lt_iff₀ h8w_pos]
        nlinarith [hw_bounds.1]
      linarith
    have htr_VK : mlTrace (hopfParams VKhb) Vhb1 = 0 := by
      have heq : mlTrace (hopfParams VKhb) Vhb1 = mlTrace (hopfParams (-84)) Vhb1 := by
        rw [mlTrace_eq, mlTrace_eq]
        unfold mlMInfDeriv mlMInf mlWInf mlInvTauW hopfParams
        rfl
      rw [heq, htr0]
    have hI_VK : mlCurrentSS (hopfParams VKhb) Vhb1 = 907 / 10 := by
      have hdiff : mlCurrentSS (hopfParams VKhb) Vhb1 - mlCurrentSS (hopfParams (-84)) Vhb1 =
          -8 * mlWInf (hopfParams (-84)) Vhb1 * (VKhb - (-84)) := by
        unfold mlCurrentSS mlMInf mlWInf hopfParams
        ring
      have hVdiff : VKhb - (-84) = (mlCurrentSS (hopfParams (-84)) Vhb1 - 907 / 10) /
          (8 * mlWInf (hopfParams (-84)) Vhb1) := by
        dsimp only [VKhb]; ring
      rw [hVdiff] at hdiff
      have hne : 8 * mlWInf (hopfParams (-84)) Vhb1 ≠ 0 := ne_of_gt h8w_pos
      have hmul : -8 * mlWInf (hopfParams (-84)) Vhb1 *
          ((mlCurrentSS (hopfParams (-84)) Vhb1 - 907 / 10) /
            (8 * mlWInf (hopfParams (-84)) Vhb1)) =
          -(mlCurrentSS (hopfParams (-84)) Vhb1 - 907 / 10) := by
        field_simp [hne]
      linarith
    have hdet_VK : 0 < mlDet (hopfParams VKhb) Vhb1 := by
      rw [mlDet_eq_currentDeriv]
      have hpref : 0 < (hopfParams VKhb).phi * mlInvTauW (hopfParams VKhb) Vhb1 / (hopfParams VKhb).C := by
        dsimp only [hopfParams]
        exact div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num)
      exact mul_pos hpref (hopf_dI_pos_on_lower Vhb1 VKhb hV_icc.1 hV_icc.2 (le_of_lt hVK_hi))
    exact ⟨Vhb1, hV_gt, hV_lt, htr0, hdet_pos, hI_lo, hI_hi,
      VKhb, hVK_lo, hVK_hi, htr_VK, hI_VK, hdet_VK⟩
  · -- Part 3: Upper Hopf localization in (7, 8)
    have hcont : ContinuousOn (mlTrace (hopfParams (-84))) (Set.Icc 7 8) :=
      (continuous_mlTrace (hopfParams (-84))).continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (mlTrace (hopfParams (-84)) 8) (mlTrace (hopfParams (-84)) 7) :=
      ⟨le_of_lt hopf_tr_neg_8, le_of_lt hopf_tr_pos_7⟩
    obtain ⟨Vhb2, hV_icc, htr0⟩ := intermediate_value_Icc' (by norm_num : (7 : ℝ) ≤ 8) hcont hmem
    have hV_gt : 7 < Vhb2 := by
      rcases lt_or_eq_of_le hV_icc.1 with h | rfl
      · exact h
      · exfalso; linarith [hopf_tr_pos_7]
    have hV_lt : Vhb2 < 8 := by
      rcases lt_or_eq_of_le hV_icc.2 with h | rfl
      · exact h
      · exfalso; linarith [hopf_tr_neg_8]
    have hdet_pos : 0 < mlDet (hopfParams (-84)) Vhb2 := by
      rw [mlDet_eq_currentDeriv]
      have hpref : 0 < (hopfParams (-84)).phi * mlInvTauW (hopfParams (-84)) Vhb2 / (hopfParams (-84)).C := by
        dsimp only [hopfParams]
        exact div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num)
      exact mul_pos hpref (hopf_dI_pos_on_upper Vhb2 hV_icc.1 hV_icc.2)
    exact ⟨Vhb2, hV_gt, hV_lt, htr0, hdet_pos⟩
  · -- Part 4: Exact 2D Hopf purely-imaginary eigenvalue criterion
    intro tr det
    constructor
    · rintro ⟨ω, hω, heq⟩
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, sq,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im] at hre him
      have htr : tr = 0 := by nlinarith
      have hdet : det = ω ^ 2 := by nlinarith
      exact ⟨htr, by rw [hdet]; exact sq_pos_of_pos hω⟩
    · rintro ⟨rfl, hdet⟩
      refine ⟨Real.sqrt det, Real.sqrt_pos.mpr hdet, ?_⟩
      have hI2 : (Complex.I * (Real.sqrt det : ℂ)) ^ 2 = -(det : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hdet)]
        ring
      rw [hI2]
      simp

/-- Theorem 3: Kramers escape-rate calculus, Fig. 14 barrier-prefactor crossover theorem, and
    unimodality / interior global maximum of the Coherence Resonance indicator (Figs. 14 & 16). -/
theorem solution_kramers_escape_and_coherence_resonance_unimodality :
    TargetKramersEscapeAndCoherenceResonanceUnimodality := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Kramers escape rate derivatives and inflection at D = ΔU / 2
    intro A dU D hA hdU hD
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hrate_pos : 0 < kramersRate A dU D := mul_pos hA (Real.exp_pos _)
    have hd1 : HasDerivAt (kramersRate A dU) (dU / D ^ 2 * kramersRate A dU D) D := by
      unfold kramersRate
      have hinv : HasDerivAt (fun x : ℝ => -dU / x) (dU / D ^ 2) D := by
        have h := ((hasDerivAt_inv hD_ne).const_mul (-dU))
        refine h.congr_deriv ?_
        field_simp [hD_ne]
      have hexp := hinv.exp.const_mul A
      refine hexp.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun x => dU / x ^ 2 * kramersRate A dU x)
        (dU * (dU - 2 * D) / D ^ 4 * kramersRate A dU D) D := by
      have hfac : HasDerivAt (fun x : ℝ => dU / x ^ 2) (-2 * dU / D ^ 3) D := by
        have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * D) D :=
          (hasDerivAt_pow 2 D).congr_deriv (by norm_num)
        have hdiv := (hasDerivAt_const D dU).div hpow (pow_ne_zero 2 hD_ne)
        refine hdiv.congr_deriv ?_
        field_simp [hD_ne]
        ring
      have hprod := hfac.mul hd1
      refine hprod.congr_deriv ?_
      field_simp [hD_ne]
      ring
    refine ⟨hd1, mul_pos (div_pos hdU (sq_pos_of_pos hD)) hrate_pos, hd2, ?_⟩
    have hpos_fac : 0 < dU / D ^ 4 * kramersRate A dU D :=
      mul_pos (div_pos hdU (pow_pos hD 4)) hrate_pos
    have hrew : dU * (dU - 2 * D) / D ^ 4 * kramersRate A dU D =
        (dU / D ^ 4 * kramersRate A dU D) * (dU - 2 * D) := by ring
    rw [hrew]
    constructor
    · intro h
      have : 0 < dU - 2 * D := pos_of_mul_pos_right h (le_of_lt hpos_fac)
      linarith
    · intro h
      exact mul_pos hpos_fac (by linarith)
  · -- Part 2: Fig. 14 barrier-prefactor crossover theorem (V_K = -84 vs V_K = -85)
    dsimp only
    set A1 : ℝ := 54215 / 10000
    set dU1 : ℝ := 6547 / 100000
    set A2 : ℝ := 58498 / 10000
    set dU2 : ℝ := 13737 / 100000
    set Dstar : ℝ := (dU2 - dU1) / Real.log (A2 / A1)
    have hratio_gt1 : 1 < A2 / A1 := by norm_num [A1, A2]
    have hratio_pos : 0 < A2 / A1 := by linarith
    have hlog_pos : 0 < Real.log (A2 / A1) := Real.log_pos hratio_gt1
    have hlog_hi : Real.log (A2 / A1) < 719 / 8000 := by
      have h1 := Real.log_le_sub_one_of_pos hratio_pos
      have h2 : A2 / A1 - 1 < 719 / 8000 := by norm_num [A1, A2]
      linarith
    have hlog_lo : 719 / 11000 < Real.log (A2 / A1) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hratio_pos
      have h2 : 719 / 11000 < 1 - (A2 / A1)⁻¹ := by norm_num [A1, A2]
      linarith
    have hdU_diff : dU2 - dU1 = 719 / 10000 := by norm_num [dU1, dU2]
    have hD_lo : 4 / 5 < Dstar := by
      dsimp only [Dstar]
      rw [hdU_diff, lt_div_iff₀ hlog_pos]
      linarith
    have hD_hi : Dstar < 11 / 10 := by
      dsimp only [Dstar]
      rw [hdU_diff, div_lt_iff₀ hlog_pos]
      linarith
    have hiff : ∀ D : ℝ, 0 < D → (kramersRate A2 dU2 D < kramersRate A1 dU1 D ↔ D < Dstar) := by
      intro D hD
      unfold kramersRate
      have hA1_pos : 0 < A1 := by norm_num [A1]
      have hA2_pos : 0 < A2 := by norm_num [A2]
      have hstep1 : A2 * Real.exp (-dU2 / D) < A1 * Real.exp (-dU1 / D) ↔
          Real.log (A2 * Real.exp (-dU2 / D)) < Real.log (A1 * Real.exp (-dU1 / D)) :=
        (Real.log_lt_log_iff (mul_pos hA2_pos (Real.exp_pos _)) (mul_pos hA1_pos (Real.exp_pos _))).symm
      rw [hstep1, Real.log_mul (ne_of_gt hA2_pos) (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (ne_of_gt hA1_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_exp]
      have hlog_div : Real.log A2 - Real.log A1 = Real.log (A2 / A1) :=
        (Real.log_div (ne_of_gt hA2_pos) (ne_of_gt hA1_pos)).symm
      constructor
      · intro h
        have h1 : Real.log (A2 / A1) < (dU2 - dU1) / D := by
          have : -dU1 / D - -dU2 / D = (dU2 - dU1) / D := by ring
          linarith
        have h2 : D * Real.log (A2 / A1) < dU2 - dU1 := by
          have := (lt_div_iff₀ hD).mp h1
          linarith
        dsimp only [Dstar]
        exact (lt_div_iff₀ hlog_pos).mpr h2
      · intro h
        have h2 : D * Real.log (A2 / A1) < dU2 - dU1 := (lt_div_iff₀ hlog_pos).mp h
        have h1 : Real.log (A2 / A1) < (dU2 - dU1) / D := (lt_div_iff₀ hD).mpr (by linarith)
        have : -dU1 / D - -dU2 / D = (dU2 - dU1) / D := by ring
        linarith
    refine ⟨hD_lo, hD_hi, hiff, (hiff (1 / 25) (by norm_num)).mpr (by linarith)⟩
  · -- Part 3: Elasticity stationarity criterion for χ(D) = Rb(D) / CV(D)
    intro Rb CV Rb' CV' D hD hRb hCV hdRb hdCV
    have hd := hdRb.div hdCV (ne_of_gt hCV)
    refine ⟨hd, ?_⟩
    have hCV2_ne : (CV D) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hCV)
    have hRb_ne : Rb D ≠ 0 := ne_of_gt hRb
    have hCV_ne : CV D ≠ 0 := ne_of_gt hCV
    have hD_ne : D ≠ 0 := ne_of_gt hD
    rw [div_eq_zero_iff]
    simp only [hCV2_ne, or_false]
    constructor
    · intro h
      have heq : Rb' * CV D = Rb D * CV' := sub_eq_zero.mp h
      field_simp [hRb_ne, hCV_ne]
      linarith
    · intro h
      have hmul : D * Rb' * CV D = D * CV' * Rb D := by
        have h1 := (div_eq_div_iff hRb_ne hCV_ne).mp h
        linarith
      have hcancel : Rb' * CV D = CV' * Rb D := mul_left_cancel₀ hD_ne (by linarith)
      linarith
  · -- Part 4: Existence of strict interior global maximum of CR indicator χ(D)
    intro c dU σ0 κ hc hdU hσ0 hκ
    set M0 : ℝ := crIndicator c dU σ0 κ dU
    have hM0_pos : 0 < M0 := by
      unfold M0 crIndicator
      positivity
    have hsmall_bound : ∀ D : ℝ, 0 < D → crIndicator c dU σ0 κ D ≤ 2 * D / (c * κ * dU ^ 2) := by
      intro D hD
      unfold crIndicator
      have harg_nn : 0 ≤ dU / D := le_of_lt (div_pos hdU hD)
      have hexp_ge : (dU / D) ^ 2 / 2 ≤ Real.exp (dU / D) := exp_lower_sq (dU / D) harg_nn
      have hden1 : c * ((dU / D) ^ 2 / 2) ≤ 1 + c * Real.exp (dU / D) := by nlinarith
      have hden2 : κ * D ≤ σ0 + κ * D := by linarith
      have hden_pos1 : 0 < c * ((dU / D) ^ 2 / 2) := by positivity
      have hden_pos2 : 0 < κ * D := mul_pos hκ hD
      have hprod_le : (c * ((dU / D) ^ 2 / 2)) * (κ * D) ≤
          (1 + c * Real.exp (dU / D)) * (σ0 + κ * D) :=
        mul_le_mul hden1 hden2 (le_of_lt hden_pos2) (by positivity)
      have hrew_l : (1 / (1 + c * Real.exp (dU / D))) / (σ0 + κ * D) =
          1 / ((1 + c * Real.exp (dU / D)) * (σ0 + κ * D)) := by rw [div_div]
      have hrew_r : 2 * D / (c * κ * dU ^ 2) = 1 / ((c * ((dU / D) ^ 2 / 2)) * (κ * D)) := by
        have hDne : D ≠ 0 := ne_of_gt hD
        have hcne : c ≠ 0 := ne_of_gt hc
        have hκne : κ ≠ 0 := ne_of_gt hκ
        have hdne : dU ≠ 0 := ne_of_gt hdU
        field_simp [hDne, hcne, hκne, hdne]
      rw [hrew_l, hrew_r]
      exact one_div_le_one_div_of_le (mul_pos hden_pos1 hden_pos2) hprod_le
    have hlarge_bound : ∀ D : ℝ, 0 < D → crIndicator c dU σ0 κ D ≤ 1 / (κ * D) := by
      intro D hD
      unfold crIndicator
      have h1 : (1 : ℝ) ≤ 1 + c * Real.exp (dU / D) := by linarith [mul_pos hc (Real.exp_pos (dU / D))]
      have h2 : κ * D ≤ σ0 + κ * D := by linarith
      have hprod : κ * D ≤ (1 + c * Real.exp (dU / D)) * (σ0 + κ * D) := by
        have := mul_le_mul h1 h2 (le_of_lt (mul_pos hκ hD)) (by positivity)
        linarith
      rw [div_div]
      exact one_div_le_one_div_of_le (mul_pos hκ hD) hprod
    set Dlo : ℝ := min (dU / 2) (c * κ * dU ^ 2 * M0 / 2)
    set Dhi : ℝ := max (2 * dU) (1 / (κ * M0))
    have hDlo_pos : 0 < Dlo := lt_min (by positivity) (by positivity)
    have hDlo_le_dU : Dlo ≤ dU := le_trans (min_le_left _ _) (by linarith)
    have hdU_le_Dhi : dU ≤ Dhi := le_trans (by linarith) (le_max_left _ _)
    have hDlo_le_Dhi : Dlo ≤ Dhi := le_trans hDlo_le_dU hdU_le_Dhi
    have hcont : ContinuousOn (crIndicator c dU σ0 κ) (Set.Icc Dlo Dhi) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hDlo_pos hx.1
      unfold crIndicator
      have hd1 : 1 + c * Real.exp (dU / x) ≠ 0 := by positivity
      have hd2 : σ0 + κ * x ≠ 0 := by positivity
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      exact ((continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hx_ne))))
        hd1).div (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hd2).continuousWithinAt
    obtain ⟨Dcr, hDcr_mem, hDcr_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hDlo_le_Dhi) hcont
    have hM0_le : M0 ≤ crIndicator c dU σ0 κ Dcr := hDcr_max ⟨hDlo_le_dU, hdU_le_Dhi⟩
    refine ⟨Dcr, lt_of_lt_of_le hDlo_pos hDcr_mem.1, ?_⟩
    intro D hD
    by_cases hlt : D < Dlo
    · have hle1 : crIndicator c dU σ0 κ D ≤ 2 * D / (c * κ * dU ^ 2) := hsmall_bound D hD
      have hD_le : D ≤ c * κ * dU ^ 2 * M0 / 2 := le_trans (le_of_lt hlt) (min_le_right _ _)
      have hle2 : 2 * D / (c * κ * dU ^ 2) ≤ M0 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < c * κ * dU ^ 2)]
        linarith
      exact le_trans (le_trans hle1 hle2) hM0_le
    · push Not at hlt
      by_cases hgt : Dhi < D
      · have hle1 : crIndicator c dU σ0 κ D ≤ 1 / (κ * D) := hlarge_bound D hD
        have hD_ge : 1 / (κ * M0) ≤ D := le_trans (le_max_right _ _) (le_of_lt hgt)
        have hle2 : 1 / (κ * D) ≤ M0 := by
          rw [div_le_iff₀ (mul_pos hκ hD)]
          have := (div_le_iff₀ (mul_pos hκ hM0_pos)).mp hD_ge
          linarith
        exact le_trans (le_trans hle1 hle2) hM0_le
      · push Not at hgt
        exact hDcr_max ⟨hlt, hgt⟩

/-! ### Helper lemmas for Target 4 (Fig. 17(a) Printed `V_Ca = 20` Erratum vs True `V_Ca = 120`) -/

private lemma fig17a_printed_ca_leak_pos (V : ℝ) :
    0 < 4 * mlMInfDeriv (fig17aParams 20) V * (V - 20) + 4 * mlMInf (fig17aParams 20) V + 2 := by
  unfold mlMInfDeriv mlMInf fig17aParams
  dsimp only
  set z : ℝ := (-6 / 5 - V) / 9
  have harg : -2 * ((V - -6 / 5) / 18) = z := by dsimp only [z]; ring
  rw [sigmoid_from_neg_exp, harg]
  have hV20 : V - 20 = -9 * z - 106 / 5 := by dsimp only [z]; ring
  rw [hV20]
  set E : ℝ := Real.exp z
  have hE_pos : 0 < E := Real.exp_pos z
  have hden_pos : 0 < (1 + E) ^ 2 := by positivity
  have hident :
      4 * (2 / 18 * (1 / (1 + E)) * (1 - 1 / (1 + E))) * (-9 * z - 106 / 5) +
        4 * (1 / (1 + E)) + 2 =
      (54 + 18 * E ^ 2 - (64 / 5 + 36 * z) * E) / (9 * (1 + E) ^ 2) := by
    have h1E : 1 + E ≠ 0 := by positivity
    field_simp [h1E]
    ring
  rw [hident]
  refine div_pos ?_ (by positivity)
  by_cases hz : z ≤ 11 / 10
  · have hquad : 62 * E < 54 + 18 * E ^ 2 := by
      nlinarith [sq_nonneg (18 * E - 31)]
    nlinarith
  · push Not at hz
    have he1 : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hez1 : z ≤ Real.exp (z - 1) := by linarith [Real.add_one_le_exp (z - 1)]
    have hE_ge : (8 / 3 : ℝ) * z ≤ E := by
      have hsplit : E = Real.exp 1 * Real.exp (z - 1) := by
        dsimp only [E]
        rw [← Real.exp_add]
        congr 1; ring
      rw [hsplit]
      nlinarith
    nlinarith

private lemma fig17a_printed_dI_pos (V : ℝ) :
    0 < mlCurrentSSDeriv (fig17aParams 20) V := by
  by_cases hV : -84 ≤ V
  · unfold mlCurrentSSDeriv
    set p := fig17aParams 20
    have hca := fig17a_printed_ca_leak_pos V
    have hw := mlWInf_bounds p V
    have hdw_pos : 0 < mlWInfDeriv p V := by
      unfold mlWInfDeriv
      have hV4 : (0 : ℝ) < p.V4 := by norm_num [p, fig17aParams]
      exact mul_pos (mul_pos (div_pos (by norm_num) hV4) hw.1) (by linarith [hw.2])
    have hp_gCa : p.gCa = 4 := rfl
    have hp_VCa : p.VCa = 20 := rfl
    have hp_gK : p.gK = 8 := rfl
    have hp_VK : p.VK = -84 := rfl
    have hp_gL : p.gL = 2 := rfl
    rw [hp_gCa, hp_VCa, hp_gK, hp_VK, hp_gL]
    have h1 : 0 ≤ 8 * mlWInfDeriv p V * (V - -84) := by nlinarith [hdw_pos, hV]
    linarith [hca, hw.1, h1]
  · push Not at hV
    unfold mlCurrentSSDeriv
    have hm_pos : 0 < mlMInf (fig17aParams 20) V := (mlMInf_bounds _ _).1
    have hw_pos : 0 < mlWInf (fig17aParams 20) V := (mlWInf_bounds _ _).1
    -- Bound negative Ca term for V < -84 (z = (-1.2 - V)/9 > 9.2)
    have hca_neg : -1 / 2 < 4 * mlMInfDeriv (fig17aParams 20) V * (V - 20) := by
      unfold mlMInfDeriv mlMInf fig17aParams
      dsimp only
      set z : ℝ := (-6 / 5 - V) / 9
      have hz_gt : 9 < z := by dsimp only [z]; linarith
      have harg : -2 * ((V - -6 / 5) / 18) = z := by dsimp only [z]; ring
      rw [sigmoid_from_neg_exp, harg]
      have hV20 : V - 20 = -(9 * z + 106 / 5) := by dsimp only [z]; ring
      rw [hV20]
      set E : ℝ := Real.exp z
      have hE_pos : 0 < E := Real.exp_pos z
      have hE_ge : z ^ 3 / 6 ≤ E := exp_lower_cube z (by linarith)
      have h1E_ge : E ≤ (1 + E) ^ 2 := by nlinarith [sq_nonneg (E - 1)]
      have hfac_eq :
          4 * (2 / 18 * (1 / (1 + E)) * (1 - 1 / (1 + E))) * -(9 * z + 106 / 5) =
          -(4 * (9 * z + 106 / 5) * E / (9 * (1 + E) ^ 2)) := by
        have h1E : 1 + E ≠ 0 := by positivity
        field_simp [h1E]
        ring
      rw [hfac_eq]
      have hnum_le : 4 * (9 * z + 106 / 5) * E ≤ 48 * z * E := by nlinarith
      have hquot : 4 * (9 * z + 106 / 5) * E / (9 * (1 + E) ^ 2) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 9 * (1 + E) ^ 2)]
        have hE_sq_ge : E * E ≤ (1 + E) ^ 2 := by nlinarith
        have hE_bound : 48 * z < (9 / 2 : ℝ) * E := by
          have hz2 : 81 < z ^ 2 := by nlinarith
          nlinarith
        nlinarith
      linarith
    -- Bound negative K term for V < -84 (s = (12 - V) / (87/10) > 11)
    have hk_neg : -1 / 2 < 8 * mlWInfDeriv (fig17aParams 20) V * (V - -84) := by
      unfold mlWInfDeriv mlWInf fig17aParams
      dsimp only
      set s : ℝ := (12 - V) / (87 / 10)
      have hs_gt : 11 < s := by dsimp only [s]; linarith
      have harg : -2 * ((V - 12) / (87 / 5)) = s := by dsimp only [s]; ring
      rw [sigmoid_from_neg_exp, harg]
      have hV84 : V - -84 = -(87 / 10 * s - 96) := by dsimp only [s]; ring
      rw [hV84]
      set F : ℝ := Real.exp s
      have hF_pos : 0 < F := Real.exp_pos s
      have hF_ge : s ^ 3 / 6 ≤ F := exp_lower_cube s (by linarith)
      have hfac_eq :
          8 * (2 / (87 / 5) * (1 / (1 + F)) * (1 - 1 / (1 + F))) * -(87 / 10 * s - 96) =
          -(8 * (87 / 10 * s - 96) * F / ((87 / 10) * (1 + F) ^ 2)) := by
        have h1F : 1 + F ≠ 0 := by positivity
        field_simp [h1F]
        ring
      rw [hfac_eq]
      have hquot : 8 * (87 / 10 * s - 96) * F / ((87 / 10) * (1 + F) ^ 2) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (87 / 10) * (1 + F) ^ 2)]
        have hF_sq : F * F ≤ (1 + F) ^ 2 := by nlinarith
        have hnum_le : 8 * (87 / 10 * s - 96) ≤ 8 * (87 / 10) * s := by linarith
        have hF_bound : 8 * s < (1 / 2 : ℝ) * F := by
          have hs2 : 121 < s ^ 2 := by nlinarith
          nlinarith
        nlinarith
      linarith
    dsimp only [fig17aParams] at *
    linarith

private lemma fig17a_true_dI_pos_m84 : 0 < mlCurrentSSDeriv (fig17aParams 120) (-84) := by
  unfold mlCurrentSSDeriv
  have hm_pos : 0 < mlMInf (fig17aParams 120) (-84) := (mlMInf_bounds _ _).1
  have hw_pos : 0 < mlWInf (fig17aParams 120) (-84) := (mlWInf_bounds _ _).1
  have hca_neg : -3 / 2 < 4 * mlMInfDeriv (fig17aParams 120) (-84) * (-84 - 120) := by
    unfold mlMInfDeriv mlMInf fig17aParams
    dsimp only
    have harg : -2 * ((-84 - -6 / 5) / 18) = (46 / 5 : ℝ) := by norm_num
    rw [sigmoid_from_neg_exp, harg]
    set E : ℝ := Real.exp (46 / 5)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_ge : (46 / 5 : ℝ) ^ 3 / 6 ≤ E := exp_lower_cube (46 / 5) (by norm_num)
    have hfac_eq :
        4 * (2 / 18 * (1 / (1 + E)) * (1 - 1 / (1 + E))) * (-84 - 120) =
        -(816 * E / (9 * (1 + E) ^ 2)) := by
      have h1E : 1 + E ≠ 0 := by positivity
      field_simp [h1E]
      ring
    rw [hfac_eq]
    have hquot : 816 * E / (9 * (1 + E) ^ 2) < 3 / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 9 * (1 + E) ^ 2)]
      have hE_sq : E * E ≤ (1 + E) ^ 2 := by nlinarith
      have h1 : (816 : ℝ) < (27 / 2 : ℝ) * E := by norm_num at hE_ge; linarith
      nlinarith
    linarith
  dsimp only [fig17aParams] at *
  linarith

private lemma fig17a_true_dI_neg_m19p2 : mlCurrentSSDeriv (fig17aParams 120) (-96 / 5) < 0 := by
  unfold mlCurrentSSDeriv mlMInfDeriv mlMInf mlWInfDeriv mlWInf fig17aParams
  dsimp only
  have harg1 : -2 * ((-96 / 5 - -6 / 5) / 18) = (2 : ℝ) := by norm_num
  have harg2 : -2 * ((-96 / 5 - 12) / (87 / 5)) = (104 / 29 : ℝ) := by norm_num
  rw [sigmoid_from_neg_exp, sigmoid_from_neg_exp, harg1, harg2]
  have he_lo : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  set E2 : ℝ := Real.exp 2
  have hE2_eq : E2 = Real.exp 1 ^ 2 := by
    dsimp only [E2]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have hE2_lo : (734 / 100 : ℝ) < E2 := by rw [hE2_eq]; nlinarith
  have hE2_hi : E2 < 740 / 100 := by rw [hE2_eq]; nlinarith
  set F : ℝ := Real.exp (104 / 29)
  have hE3_eq : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    ring
  have hF_lo : (199 / 10 : ℝ) < F := by
    have hlt : Real.exp 3 < F := Real.exp_lt_exp.mpr (by norm_num)
    have h3 : (199 / 10 : ℝ) < Real.exp 1 ^ 3 := by
      have h2 : (271 / 100 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
      nlinarith
    linarith [hE3_eq]
  have h1E2 : 1 + E2 ≠ 0 := by linarith
  have h1F : 1 + F ≠ 0 := by linarith
  have hm_hi : 4 * (1 / (1 + E2)) < 48 / 100 := by
    rw [mul_one_div]
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hdm_hi : 4 * (2 / 18 * (1 / (1 + E2)) * (1 - 1 / (1 + E2))) * (-96 / 5 - 120) < -64 / 10 := by
    have heq : 4 * (2 / 18 * (1 / (1 + E2)) * (1 - 1 / (1 + E2))) * (-96 / 5 - 120) =
        -(2784 * E2 / (45 * (1 + E2) ^ 2)) := by
      field_simp [h1E2]
      ring
    rw [heq]
    have hgt : 64 / 10 < 2784 * E2 / (45 * (1 + E2) ^ 2) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 45 * (1 + E2) ^ 2)]
      nlinarith
    linarith
  have hw_hi : 8 * (1 / (1 + F)) < 4 / 10 := by
    rw [mul_one_div]
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hdw_hi : 8 * (2 / (87 / 5) * (1 / (1 + F)) * (1 - 1 / (1 + F))) * (-96 / 5 - -84) < 3 := by
    have heq : 8 * (2 / (87 / 5) * (1 / (1 + F)) * (1 - 1 / (1 + F))) * (-96 / 5 - -84) =
        5184 * F / (87 * (1 + F) ^ 2) := by
      field_simp [h1F]
      ring
    rw [heq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 87 * (1 + F) ^ 2)]
    have hFsq : F * F < (1 + F) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Theorem 4: Published Erratum #1 — Fig. 17(a) printed `V_Ca = 20 mV` globally destroys all
    saddle-node, Hopf, and limit-cycle bifurcations (`I_ss' > 0, det > 0, div < 0`), while corrected
    `V_Ca = 120 mV` restores the two Class-I SNIC saddle-node folds. -/
theorem solution_fig17a_printed_vca_erratum_and_true_snic :
    TargetFig17aPrintedVCaErratumAndTrueSNIC := by
  have hall_printed : ∀ V : ℝ,
      0 < mlCurrentSSDeriv (fig17aParams 20) V ∧
      0 < mlDet (fig17aParams 20) V ∧
      mlTrace (fig17aParams 20) V < 0 ∧
      ∀ w : ℝ, 0 ≤ w → mlDiv (fig17aParams 20) V w < 0 := by
    intro V
    have hdI := fig17a_printed_dI_pos V
    have hdet : 0 < mlDet (fig17aParams 20) V := by
      rw [mlDet_eq_currentDeriv]
      have hpref : 0 < (fig17aParams 20).phi * mlInvTauW (fig17aParams 20) V / (fig17aParams 20).C := by
        dsimp only [fig17aParams]
        exact div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num)
      exact mul_pos hpref hdI
    have hdiv : ∀ w : ℝ, 0 ≤ w → mlDiv (fig17aParams 20) V w < 0 := by
      intro w hw
      unfold mlDiv
      set p := fig17aParams 20
      have hca := fig17a_printed_ca_leak_pos V
      have hcosh : 0 < mlInvTauW p V := Real.cosh_pos _
      have hp_gCa : p.gCa = 4 := rfl
      have hp_VCa : p.VCa = 20 := rfl
      have hp_gK : p.gK = 8 := rfl
      have hp_gL : p.gL = 2 := rfl
      have hp_C : p.C = 20 := rfl
      have hp_phi : p.phi = 67 / 1000 := rfl
      rw [hp_gCa, hp_VCa, hp_gK, hp_gL, hp_C, hp_phi]
      have hnum : -4 * mlMInfDeriv p V * (V - 20) - 4 * mlMInf p V - 8 * w - 2 < 0 := by
        linarith [hca, hw]
      have h1 : (-4 * mlMInfDeriv p V * (V - 20) - 4 * mlMInf p V - 8 * w - 2) / 20 < 0 :=
        div_neg_of_neg_of_pos hnum (by norm_num)
      have h2 : 0 < (67 / 1000 : ℝ) * mlInvTauW p V := mul_pos (by norm_num) hcosh
      linarith
    have htr : mlTrace (fig17aParams 20) V < 0 := by
      have heq : mlTrace (fig17aParams 20) V = mlDiv (fig17aParams 20) V (mlWInf (fig17aParams 20) V) := by
        rw [mlTrace_eq]; rfl
      rw [heq]
      exact hdiv _ (le_of_lt (mlWInf_bounds _ _).1)
    exact ⟨hdI, hdet, htr, hdiv⟩
  refine ⟨hall_printed, ?_, ?_⟩
  · -- Strict monotonicity of I_ss at printed V_Ca = 20
    exact strictMono_of_deriv_pos fun V => by
      rw [(mlCurrentSS_hasDerivAt (fig17aParams 20) V).deriv]
      exact (hall_printed V).1
  · -- Corrected V_Ca = 120: two saddle-node folds via IVT
    have hdI_120 : 0 < mlCurrentSSDeriv (fig17aParams 120) 120 := by
      unfold mlCurrentSSDeriv
      set p := fig17aParams 120
      have hm := mlMInf_bounds p 120
      have hw := mlWInf_bounds p 120
      have hdw : 0 < mlWInfDeriv p 120 := by
        unfold mlWInfDeriv
        have hV4 : (0 : ℝ) < p.V4 := by norm_num [p, fig17aParams]
        exact mul_pos (mul_pos (div_pos (by norm_num) hV4) hw.1) (by linarith [hw.2])
      have hp_gCa : p.gCa = 4 := rfl
      have hp_VCa : p.VCa = 120 := rfl
      have hp_gK : p.gK = 8 := rfl
      have hp_VK : p.VK = -84 := rfl
      have hp_gL : p.gL = 2 := rfl
      rw [hp_gCa, hp_VCa, hp_gK, hp_VK, hp_gL]
      linarith [hm.1, hw.1, hdw]
    have hcont_det : Continuous (mlDet (fig17aParams 120)) := by
      have hrew : mlDet (fig17aParams 120) = fun V =>
          ((fig17aParams 120).phi * mlInvTauW (fig17aParams 120) V / (fig17aParams 120).C) *
            mlCurrentSSDeriv (fig17aParams 120) V := by
        ext V; exact mlDet_eq_currentDeriv _ V
      rw [hrew]
      unfold mlInvTauW mlCurrentSSDeriv mlMInfDeriv mlWInfDeriv mlMInf mlWInf
      have htanh_cont : Continuous Real.tanh :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh_eq x).continuousAt
      fun_prop
    have hdet_m84 : 0 < mlDet (fig17aParams 120) (-84) := by
      rw [mlDet_eq_currentDeriv]
      dsimp only [fig17aParams]
      exact mul_pos (div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num)) fig17a_true_dI_pos_m84
    have hdet_m19p2 : mlDet (fig17aParams 120) (-96 / 5) < 0 := by
      rw [mlDet_eq_currentDeriv]
      dsimp only [fig17aParams]
      exact mul_neg_of_pos_of_neg (div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num))
        fig17a_true_dI_neg_m19p2
    have hdet_120 : 0 < mlDet (fig17aParams 120) 120 := by
      rw [mlDet_eq_currentDeriv]
      dsimp only [fig17aParams]
      exact mul_pos (div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num)) hdI_120
    obtain ⟨Vsn1, h1_icc, h1_eq⟩ := intermediate_value_Icc' (by norm_num : (-84 : ℝ) ≤ -96 / 5)
      hcont_det.continuousOn ⟨le_of_lt hdet_m19p2, le_of_lt hdet_m84⟩
    have h1_gt : -84 < Vsn1 := by
      rcases lt_or_eq_of_le h1_icc.1 with h | rfl
      · exact h
      · exfalso; linarith [hdet_m84]
    have h1_lt : Vsn1 < -96 / 5 := by
      rcases lt_or_eq_of_le h1_icc.2 with h | rfl
      · exact h
      · exfalso; linarith [hdet_m19p2]
    obtain ⟨Vsn2, h2_icc, h2_eq⟩ := intermediate_value_Icc (by norm_num : (-96 / 5 : ℝ) ≤ 120)
      hcont_det.continuousOn ⟨le_of_lt hdet_m19p2, le_of_lt hdet_120⟩
    have h2_gt : -96 / 5 < Vsn2 := by
      rcases lt_or_eq_of_le h2_icc.1 with h | rfl
      · exact h
      · exfalso; linarith [hdet_m19p2]
    have h2_lt : Vsn2 < 120 := by
      rcases lt_or_eq_of_le h2_icc.2 with h | rfl
      · exact h
      · exfalso; linarith [hdet_120]
    exact ⟨fig17a_true_dI_pos_m84, fig17a_true_dI_neg_m19p2, hdI_120,
      ⟨Vsn1, h1_gt, h1_lt, h1_eq⟩, ⟨Vsn2, h2_gt, h2_lt, h2_eq⟩⟩

/-! ### Helper lemmas for Target 5 & Target 6 (Sample-Mean & Autocorrelation/NPE Audits) -/

private lemma sampleMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    sampleMean (fun _ : Fin n => c) = c := by
  unfold sampleMean
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn_ne]

private lemma sampleMean_sub {n : ℕ} (x y : Fin n → ℝ) :
    sampleMean (fun i => x i - y i) = sampleMean x - sampleMean y := by
  unfold sampleMean
  rw [Finset.sum_sub_distrib, sub_div]

private lemma sampleMean_centered {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sampleMean (centered x) = 0 := by
  unfold centered
  rw [sampleMean_sub, sampleMean_const hn, sub_self]

/-- Theorem 5: Published Erratum #2 — rigorous audit of inline autocorrelation equations
    `e013`, `e009`, and `e012`, together with Cauchy-Schwarz validation of the corrected law. -/
theorem solution_autocorrelation_formula_errata_audit :
    TargetAutocorrelationFormulaErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: e013 self-referential centering forces mean = μ/2
    intro n V Vbar hn hrec
    have hmean : sampleMean Vbar = sampleMean V - sampleMean Vbar := by
      have hfun : Vbar = fun i => V i - sampleMean Vbar := funext hrec
      conv_lhs => rw [hfun]
      rw [sampleMean_sub, sampleMean_const hn]
    have hhalf : sampleMean Vbar = sampleMean V / 2 := by linarith
    refine ⟨hhalf, ?_⟩
    intro i
    rw [hrec i, hhalf]
  · -- Part 2: e009 single overbar on product identically vanishes
    intro n x y hn
    exact sampleMean_centered hn (fun i => x i * y i)
  · -- Part 3: Corrected autocorrelation satisfies ρ(0) = 1 and |ρ| ≤ 1 via Cauchy-Schwarz
    intro n x y hn hVx hVy
    constructor
    · have hsq : (fun i => centered x i * centered x i) = fun i => (centered x i) ^ 2 := by
        ext i; ring
      rw [hsq]
      exact div_self (ne_of_gt hVx)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (centered x) (centered y)
      have hsq_le : (sampleMean (fun i => centered x i * centered y i)) ^ 2 ≤
          sampleVar x * sampleVar y := by
        unfold sampleVar sampleMean
        rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
      have hsqrt_le : Real.sqrt ((sampleMean (fun i => centered x i * centered y i)) ^ 2) ≤
          Real.sqrt (sampleVar x * sampleVar y) := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (le_of_lt hVx)] at hsqrt_le
      exact hsqrt_le
  · -- Part 4: e012 denominator vanishes under standard centering and breaks normalization under e013
    intro n V hn
    refine ⟨sampleMean_centered hn (fun i => (V i) ^ 2), ?_⟩
    dsimp only
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    set μ := sampleMean V
    have hsumV : ∑ i : Fin n, V i = (n : ℝ) * μ := by
      dsimp only [μ, sampleMean]
      field_simp [hn_ne]
    have hvar_expand : sampleVar V = sampleMean (fun i => (V i) ^ 2) - μ ^ 2 := by
      have hgoal : sampleVar V = (∑ i : Fin n, (V i - μ) ^ 2) / (n : ℝ) := rfl
      rw [hgoal]
      have hexp : ∑ i : Fin n, (V i - μ) ^ 2 =
          (∑ i : Fin n, (V i) ^ 2) - 2 * μ * (∑ i : Fin n, V i) + (n : ℝ) * μ ^ 2 := by
        have h1 : ∑ i : Fin n, (V i - μ) ^ 2 =
            ∑ i : Fin n, ((V i) ^ 2 - 2 * μ * V i + μ ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro i _; ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, hsumV]
      unfold sampleMean
      field_simp [hn_ne]
      ring
    constructor
    · unfold sampleMean
      have hexp : ∑ i : Fin n, (V i - μ / 2) ^ 2 =
          (∑ i : Fin n, (V i) ^ 2) - μ * (∑ i : Fin n, V i) + (n : ℝ) * (μ ^ 2 / 4) := by
        have h1 : ∑ i : Fin n, (V i - μ / 2) ^ 2 =
            ∑ i : Fin n, ((V i) ^ 2 - μ * V i + μ ^ 2 / 4) := by
          refine Finset.sum_congr rfl ?_
          intro i _; ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, hsumV, hvar_expand]
      unfold sampleMean
      field_simp [hn_ne]
    · rw [sampleMean_sub, sampleMean_const hn, hvar_expand]
      ring
  · -- Part 5: Concrete Fin 2 witnesses Vosc = ![1, -1] (gives 2) and Vconst = ![1, 1] (gives 1/2)
    dsimp only
    unfold sampleVar centered sampleMean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Theorem 6: Published Errata #3 & #4 — NPE Methods `b = 1` degeneracy (`NPE ≡ 1` even for
    deterministic period-2 signals), state-vector dimension & Eq. (3) index overflow, and Results
    p. 6 swapped quiescent vs burst experimental CVs. -/
theorem solution_npe_methods_and_cv_swap_audit :
    TargetNPEMethodsAndCVSwapAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: b = 1 (all-points predictor = sampleMean) forces NPE = 1 identically
    intro K t _hK hVt
    dsimp only
    have hden_pos : 0 < sampleMean (fun n => (sampleMean t - t n) ^ 2) := by
      have heq : (fun n => (sampleMean t - t n) ^ 2) = fun n => (centered t n) ^ 2 := by
        ext n; unfold centered; ring
      rw [heq]
      exact hVt
    exact div_self (ne_of_gt (Real.sqrt_pos.mpr hden_pos))
  · -- Part 2: Concrete period-2 witness (1, 2, 1, 2) comparing b = 1 (NPE = 1) vs 1-NN (NPE = 0)
    dsimp only
    have hvar : 0 < sampleVar (![1, 2, 1, 2] : Fin 4 → ℝ) := by
      unfold sampleVar centered sampleMean
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
    have hden_pos : 0 < sampleMean (fun n : Fin 4 =>
        (sampleMean (![1, 2, 1, 2] : Fin 4 → ℝ) - (![1, 2, 1, 2] : Fin 4 → ℝ) n) ^ 2) := by
      have heq : (fun n : Fin 4 =>
          (sampleMean (![1, 2, 1, 2] : Fin 4 → ℝ) - (![1, 2, 1, 2] : Fin 4 → ℝ) n) ^ 2) =
          fun n => (centered (![1, 2, 1, 2] : Fin 4 → ℝ) n) ^ 2 := by
        ext n; unfold centered; ring
      rw [heq]; exact hvar
    refine ⟨hvar, div_self (ne_of_gt (Real.sqrt_pos.mpr hden_pos)), ?_⟩
    have hnum0 : sampleMean (fun n : Fin 4 =>
        ((![1, 2, 1, 2] : Fin 4 → ℝ) n - (![1, 2, 1, 2] : Fin 4 → ℝ) n) ^ 2) = 0 := by
      unfold sampleMean
      simp
    rw [hnum0, Real.sqrt_zero, zero_div]
  · -- Part 3: Delay-vector dimension mismatch and Eq. (3) index overflow
    intro m L h n hm hmL hmh
    simp only [Nat.card_Icc]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · -- Part 4: Swapped quiescent (59.18%) vs burst (72.52%) experimental CVs
    norm_num

end BioProblems.Proofs.MorrisLecarOnOffHopfFiring
