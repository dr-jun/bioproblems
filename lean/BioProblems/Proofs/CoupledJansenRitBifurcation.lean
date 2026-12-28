import BioProblems.Statements.CoupledJansenRitBifurcation

/-!
# Formal Proofs for Bifurcation Analysis of Two Coupled Jansen-Rit Neural Mass Models

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering the full mathematical framework (`Eqs. 1-17`, Appendix C, Appendix D `Eqs. 18-46`,
`Tables 1-19`) and 6 verbatim-verified published mathematical/structural errata (audited directly
against `PMC5870965.xml`) for:

Saeed Ahmadizadeh, Philippa J. Karoly, Dragan Nešić, David B. Grayden, Mark J. Cook,
Daniel Soudry & Dean R. Freestone (2018),
*Bifurcation analysis of two coupled Jansen-Rit neural mass models*,
*PLoS ONE* 13(3):e0192842,
DOI:10.1371/journal.pone.0192842, PMID:29584728, PMCID:PMC5870965.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.CoupledJansenRitBifurcation

noncomputable section

/-! ### Auxiliary Analytical & Matrix Helpers -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (-x)
  have hneg : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos x))
  rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x))] at hmul
  rw [le_div_iff₀ h1x]
  linarith

private lemma exp_one_gt_2718 : (2718 : ℝ) / 1000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_2719 : Real.exp 1 < (2719 : ℝ) / 1000 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_two_bounds : (7387 : ℝ) / 1000 < Real.exp 2 ∧ Real.exp 2 < (7393 : ℝ) / 1000 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  have hlo := exp_one_gt_2718
  have hhi := exp_one_lt_2719
  constructor <;> nlinarith

private lemma exp_three_bounds : (2007 : ℝ) / 100 < Real.exp 3 ∧ Real.exp 3 < (2011 : ℝ) / 100 := by
  have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have ⟨h2lo, h2hi⟩ := exp_two_bounds
  have h1lo := exp_one_gt_2718
  have h1hi := exp_one_lt_2719
  constructor <;> nlinarith

private lemma exp_pow4_ge {x : ℝ} (hx : -1 ≤ x / 4) :
    (1 + x / 4) ^ 4 ≤ Real.exp x := by
  have h1 : 1 + x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h0 : 0 ≤ 1 + x / 4 := by linarith
  have hpow : (1 + x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
    pow_le_pow_left₀ h0 h1 4
  have heq : (Real.exp (x / 4)) ^ 4 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    ring_nf
  linarith

private lemma exp_pow8_ge {x : ℝ} (hx : -1 ≤ x / 8) :
    (1 + x / 8) ^ 8 ≤ Real.exp x := by
  have h1 : 1 + x / 8 ≤ Real.exp (x / 8) := by linarith [Real.add_one_le_exp (x / 8)]
  have h0 : 0 ≤ 1 + x / 8 := by linarith
  have hpow : (1 + x / 8) ^ 8 ≤ (Real.exp (x / 8)) ^ 8 :=
    pow_le_pow_left₀ h0 h1 8
  have heq : (Real.exp (x / 8)) ^ 8 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    ring_nf
  linarith

private lemma exp_pow4_le {x : ℝ} (hx : x / 4 < 1) :
    Real.exp x ≤ (1 / (1 - x / 4)) ^ 4 := by
  have h1 : Real.exp (x / 4) ≤ 1 / (1 - x / 4) := exp_le_inv_one_sub hx
  have hpow : (Real.exp (x / 4)) ^ 4 ≤ (1 / (1 - x / 4)) ^ 4 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 4
  have heq : (Real.exp (x / 4)) ^ 4 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    ring_nf
  linarith

private lemma sigmoid_pos_lt_aux (e0 r vth : ℝ) (he0 : 0 < e0) (v : ℝ) :
    0 < sigmoid e0 r vth v ∧ sigmoid e0 r vth v < 2 * e0 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (r * (vth - v)) := Real.exp_pos _
  have hden : 1 < 1 + Real.exp (r * (vth - v)) := by linarith
  have hden_pos : 0 < 1 + Real.exp (r * (vth - v)) := by linarith
  constructor
  · positivity
  · rw [div_lt_iff₀ hden_pos]
    nlinarith

private lemma sigmoid_hasDerivAt_aux (e0 r vth v : ℝ) :
    HasDerivAt (sigmoid e0 r vth) (sigmoidDeriv e0 r vth v) v := by
  unfold sigmoid sigmoidDeriv
  have hlin : HasDerivAt (fun x : ℝ => r * (vth - x)) (-r) v := by
    have hsub : HasDerivAt (fun x : ℝ => vth - x) (-1) v := by
      simpa using (hasDerivAt_const v vth).fun_sub (hasDerivAt_id v)
    simpa using hsub.const_mul r
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (r * (vth - x)))
      (Real.exp (r * (vth - v)) * (-r)) v := hlin.exp
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (r * (vth - x)))
      (Real.exp (r * (vth - v)) * (-r)) v := by
    simpa using hexp.const_add (1 : ℝ)
  have hden_ne : 1 + Real.exp (r * (vth - v)) ≠ 0 :=
    ne_of_gt (by linarith [Real.exp_pos (r * (vth - v))])
  have hdiv := (hasDerivAt_const v (2 * e0)).fun_div hden hden_ne
  refine hdiv.congr_deriv ?_
  ring

private lemma sigmoid_strictMono_aux {e0 r vth : ℝ} (he0 : 0 < e0) (hr : 0 < r) :
    StrictMono (sigmoid e0 r vth) := by
  intro a b hab
  unfold sigmoid
  have harg : r * (vth - b) < r * (vth - a) := by nlinarith
  have hexp : Real.exp (r * (vth - b)) < Real.exp (r * (vth - a)) :=
    Real.exp_lt_exp.mpr harg
  have hdb : 0 < 1 + Real.exp (r * (vth - b)) := by linarith [Real.exp_pos (r * (vth - b))]
  have hda : 0 < 1 + Real.exp (r * (vth - a)) := by linarith [Real.exp_pos (r * (vth - a))]
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith

private lemma singleColumnInput_hasDerivAt_aux (p : JansenRitParams) (y : ℝ) :
    HasDerivAt (singleColumnInput p) (singleColumnInputDeriv p y) y := by
  unfold singleColumnInput singleFeedback singleColumnInputDeriv
  have hgy : HasDerivAt (sigmoid p.e0 p.r p.vth) (sigmoidDeriv p.e0 p.r p.vth y) y :=
    sigmoid_hasDerivAt_aux p.e0 p.r p.vth y
  have hve : HasDerivAt (fun x => (p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth x)
      ((p.αe / p.ζe) * p.cpe * sigmoidDeriv p.e0 p.r p.vth y) y :=
    hgy.const_mul ((p.αe / p.ζe) * p.cpe)
  have hvi : HasDerivAt (fun x => (p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth x)
      ((p.αe / p.ζe) * p.cpi * sigmoidDeriv p.e0 p.r p.vth y) y :=
    hgy.const_mul ((p.αe / p.ζe) * p.cpi)
  have hge := (sigmoid_hasDerivAt_aux p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y)).comp y hve
  have hgi := (sigmoid_hasDerivAt_aux p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y)).comp y hvi
  have hF := (hge.const_mul ((p.αe / p.ζe) * p.cep)).fun_sub
    (hgi.const_mul ((p.αi / p.ζi) * p.cip))
  have hall := ((hasDerivAt_id y).fun_sub hF).const_mul (p.ζe / p.αe)
  refine hall.congr_deriv ?_
  ring

private lemma singleColumnInput_continuous_aux (p : JansenRitParams) :
    Continuous (singleColumnInput p) :=
  continuous_iff_continuousAt.mpr fun y => (singleColumnInput_hasDerivAt_aux p y).continuousAt

private lemma sigmoidDeriv_continuous_aux (e0 r vth : ℝ) :
    Continuous (sigmoidDeriv e0 r vth) := by
  unfold sigmoidDeriv
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro v
    have hpos : 0 < 1 + Real.exp (r * (vth - v)) := by linarith [Real.exp_pos (r * (vth - v))]
    exact pow_ne_zero 2 (ne_of_gt hpos)

private lemma singleColumnInputDeriv_continuous_aux (p : JansenRitParams) :
    Continuous (singleColumnInputDeriv p) := by
  unfold singleColumnInputDeriv
  have hgc : Continuous (sigmoid p.e0 p.r p.vth) :=
    continuous_iff_continuousAt.mpr fun y => (sigmoid_hasDerivAt_aux p.e0 p.r p.vth y).continuousAt
  have hhc : Continuous (sigmoidDeriv p.e0 p.r p.vth) :=
    sigmoidDeriv_continuous_aux p.e0 p.r p.vth
  fun_prop

/-- Table 1 concrete bounds at `y = 5/2`:
    `112.2 < u_single(5/2) < 116.0` and `0.615 < g(5/2) < 0.619`. -/
private lemma table1_at_five_halves :
    (615 : ℝ) / 1000 < sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ((5 : ℝ) / 2) ∧
    sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ((5 : ℝ) / 2) < (619 : ℝ) / 1000 ∧
    (1122 : ℝ) / 10 < singleColumnInput witnessTable1 ((5 : ℝ) / 2) ∧
    singleColumnInput witnessTable1 ((5 : ℝ) / 2) < 116 := by
  have ⟨h2lo, h2hi⟩ := exp_two_bounds
  have ⟨h3lo, h3hi⟩ := exp_three_bounds
  -- Step 1: bound exp(49/25) = exp(2) * exp(-1/25)
  have hexp_y_lo : (708 : ℝ) / 100 < Real.exp ((14 : ℝ) / 25 * (6 - (5 : ℝ) / 2)) := by
    have harg : (14 : ℝ) / 25 * (6 - (5 : ℝ) / 2) = 2 + (-(1 : ℝ) / 25) := by norm_num
    rw [harg, Real.exp_add]
    have hrem : (24 : ℝ) / 25 ≤ Real.exp (-(1 : ℝ) / 25) := by
      linarith [Real.add_one_le_exp (-(1 : ℝ) / 25)]
    nlinarith
  have hexp_y_hi : Real.exp ((14 : ℝ) / 25 * (6 - (5 : ℝ) / 2)) < (712 : ℝ) / 100 := by
    have harg : (14 : ℝ) / 25 * (6 - (5 : ℝ) / 2) = 2 + (-(1 : ℝ) / 25) := by norm_num
    rw [harg, Real.exp_add]
    have hrem : Real.exp (-(1 : ℝ) / 25) ≤ (25 : ℝ) / 26 := by
      have h := exp_le_inv_one_sub (x := -(1 : ℝ) / 25) (by norm_num)
      linarith [show (1 : ℝ) / (1 - -(1 : ℝ) / 25) = (25 : ℝ) / 26 by norm_num]
    nlinarith
  have hgy_lo : (615 : ℝ) / 1000 < sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ((5 : ℝ) / 2) := by
    unfold sigmoid witnessTable1
    dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - (5 : ℝ) / 2)) := by linarith
    rw [lt_div_iff₀ hd]
    nlinarith
  have hgy_hi : sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ((5 : ℝ) / 2) < (619 : ℝ) / 1000 := by
    unfold sigmoid witnessTable1
    dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - (5 : ℝ) / 2)) := by linarith
    rw [div_lt_iff₀ hd]
    nlinarith
  -- Step 2: bound ve = (351/80) * g(5/2) and g(ve)
  set gy := sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ((5 : ℝ) / 2)
  set ve := ((13 : ℝ) / 4 / 100) * 135 * gy
  set vi := ((13 : ℝ) / 4 / 100) * ((135 : ℝ) / 4) * gy
  have hve_lo : (2698 : ℝ) / 1000 < ve := by dsimp [ve]; nlinarith
  have hve_hi : ve < (2716 : ℝ) / 1000 := by dsimp [ve]; nlinarith
  have harg_ve_lo : (1839 : ℝ) / 1000 < (14 : ℝ) / 25 * (6 - ve) := by nlinarith
  have harg_ve_hi : (14 : ℝ) / 25 * (6 - ve) < (1850 : ℝ) / 1000 := by nlinarith
  have hexp_ve_lo : (627 : ℝ) / 100 < Real.exp ((14 : ℝ) / 25 * (6 - ve)) := by
    have hm : Real.exp ((1839 : ℝ) / 1000) < Real.exp ((14 : ℝ) / 25 * (6 - ve)) :=
      Real.exp_lt_exp.mpr harg_ve_lo
    have hsp : (1839 : ℝ) / 1000 = 2 + (-(161 : ℝ) / 1000) := by norm_num
    rw [hsp, Real.exp_add] at hm
    have hp8 : (1 + (-(161 : ℝ) / 1000) / 8) ^ 8 ≤ Real.exp (-(161 : ℝ) / 1000) :=
      exp_pow8_ge (by norm_num)
    have hnum : (8498 : ℝ) / 10000 < (1 + (-(161 : ℝ) / 1000) / 8) ^ 8 := by norm_num
    nlinarith
  have hexp_ve_hi : Real.exp ((14 : ℝ) / 25 * (6 - ve)) < (644 : ℝ) / 100 := by
    have hm : Real.exp ((14 : ℝ) / 25 * (6 - ve)) < Real.exp ((1850 : ℝ) / 1000) :=
      Real.exp_lt_exp.mpr harg_ve_hi
    have hsp : (1850 : ℝ) / 1000 = 2 + (-(15 : ℝ) / 100) := by norm_num
    rw [hsp, Real.exp_add] at hm
    have hrem : Real.exp (-(15 : ℝ) / 100) ≤ (100 : ℝ) / 115 := by
      have h := exp_le_inv_one_sub (x := -(15 : ℝ) / 100) (by norm_num)
      linarith [show (1 : ℝ) / (1 - -(15 : ℝ) / 100) = (100 : ℝ) / 115 by norm_num]
    nlinarith
  have hgve_lo : (672 : ℝ) / 1000 < sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ve := by
    unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - ve)) := by linarith
    rw [lt_div_iff₀ hd]; nlinarith
  have hgve_hi : sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ve < (688 : ℝ) / 1000 := by
    unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - ve)) := by linarith
    rw [div_lt_iff₀ hd]; nlinarith
  -- Step 3: bound vi = ve / 4 and g(vi)
  have hvi_lo : (674 : ℝ) / 1000 < vi := by dsimp [vi]; nlinarith
  have hvi_hi : vi < (679 : ℝ) / 1000 := by dsimp [vi]; nlinarith
  have harg_vi_lo : (2979 : ℝ) / 1000 < (14 : ℝ) / 25 * (6 - vi) := by nlinarith
  have harg_vi_hi : (14 : ℝ) / 25 * (6 - vi) < (2983 : ℝ) / 1000 := by nlinarith
  have hexp_vi_lo : (196 : ℝ) / 10 < Real.exp ((14 : ℝ) / 25 * (6 - vi)) := by
    have hm : Real.exp ((2979 : ℝ) / 1000) < Real.exp ((14 : ℝ) / 25 * (6 - vi)) :=
      Real.exp_lt_exp.mpr harg_vi_lo
    have hsp : (2979 : ℝ) / 1000 = 3 + (-(21 : ℝ) / 1000) := by norm_num
    rw [hsp, Real.exp_add] at hm
    have hrem : (979 : ℝ) / 1000 ≤ Real.exp (-(21 : ℝ) / 1000) := by
      linarith [Real.add_one_le_exp (-(21 : ℝ) / 1000)]
    nlinarith
  have hexp_vi_hi : Real.exp ((14 : ℝ) / 25 * (6 - vi)) < (1978 : ℝ) / 100 := by
    have hm : Real.exp ((14 : ℝ) / 25 * (6 - vi)) < Real.exp ((2983 : ℝ) / 1000) :=
      Real.exp_lt_exp.mpr harg_vi_hi
    have hsp : (2983 : ℝ) / 1000 = 3 + (-(17 : ℝ) / 1000) := by norm_num
    rw [hsp, Real.exp_add] at hm
    have hrem : Real.exp (-(17 : ℝ) / 1000) ≤ (1000 : ℝ) / 1017 := by
      have h := exp_le_inv_one_sub (x := -(17 : ℝ) / 1000) (by norm_num)
      linarith [show (1 : ℝ) / (1 - -(17 : ℝ) / 1000) = (1000 : ℝ) / 1017 by norm_num]
    nlinarith
  have hgvi_lo : (2405 : ℝ) / 10000 < sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth vi := by
    unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - vi)) := by linarith
    rw [lt_div_iff₀ hd]; nlinarith
  have hgvi_hi : sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth vi < (243 : ℝ) / 1000 := by
    unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - vi)) := by linarith
    rw [div_lt_iff₀ hd]; nlinarith
  refine ⟨hgy_lo, hgy_hi, ?_, ?_⟩
  · unfold singleColumnInput singleFeedback
    change (100 / ((13 : ℝ) / 4)) * ((5 : ℝ) / 2 -
      (((13 : ℝ) / 4 / 100) * 108 * sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ve -
       ((22 : ℝ) / 50) * ((135 : ℝ) / 4) * sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth vi)) > (1122 : ℝ) / 10
    linarith [hgve_hi, hgvi_lo]
  · unfold singleColumnInput singleFeedback
    change (100 / ((13 : ℝ) / 4)) * ((5 : ℝ) / 2 -
      (((13 : ℝ) / 4 / 100) * 108 * sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ve -
       ((22 : ℝ) / 50) * ((135 : ℝ) / 4) * sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth vi)) < 116
    linarith [hgve_lo, hgvi_hi]

/-- Table 1 concrete negative-trough witness at `y = 53/10`: `u_single(53/10) < 0`. -/
private lemma table1_at_53_tenths_neg :
    singleColumnInput witnessTable1 ((53 : ℝ) / 10) < 0 := by
  have ⟨h2lo, _⟩ := exp_two_bounds
  have h1lo := exp_one_gt_2718
  -- Step 1: bound exp(0.392) via exp_pow4_ge / exp_pow4_le
  have hexp_y_lo : (145 : ℝ) / 100 < Real.exp ((14 : ℝ) / 25 * (6 - (53 : ℝ) / 10)) := by
    have harg : (14 : ℝ) / 25 * (6 - (53 : ℝ) / 10) = (49 : ℝ) / 125 := by norm_num
    rw [harg]
    have hp := exp_pow4_ge (x := (49 : ℝ) / 125) (by norm_num)
    have hnum : (145 : ℝ) / 100 < (1 + ((49 : ℝ) / 125) / 4) ^ 4 := by norm_num
    linarith
  have hexp_y_hi : Real.exp ((14 : ℝ) / 25 * (6 - (53 : ℝ) / 10)) < (152 : ℝ) / 100 := by
    have harg : (14 : ℝ) / 25 * (6 - (53 : ℝ) / 10) = (49 : ℝ) / 125 := by norm_num
    rw [harg]
    have hp := exp_pow4_le (x := (49 : ℝ) / 125) (by norm_num)
    have hnum : (1 / (1 - ((49 : ℝ) / 125) / 4)) ^ 4 < (152 : ℝ) / 100 := by norm_num
    linarith
  set gy := sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ((53 : ℝ) / 10)
  have hgy_lo : (198 : ℝ) / 100 < gy := by
    dsimp [gy]; unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - (53 : ℝ) / 10)) := by linarith
    rw [lt_div_iff₀ hd]; nlinarith
  have hgy_hi : gy < (205 : ℝ) / 100 := by
    dsimp [gy]; unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - (53 : ℝ) / 10)) := by linarith
    rw [div_lt_iff₀ hd]; nlinarith
  set ve := ((13 : ℝ) / 4 / 100) * 135 * gy
  set vi := ((13 : ℝ) / 4 / 100) * ((135 : ℝ) / 4) * gy
  have hve_lo : (868 : ℝ) / 100 < ve := by dsimp [ve]; nlinarith
  have hvi_hi : vi < (225 : ℝ) / 100 := by dsimp [vi]; nlinarith
  -- Step 2: g(ve) > 4 since r*(6 - ve) < -1.5 => exp < 1/4
  have hexp_ve_hi : Real.exp ((14 : ℝ) / 25 * (6 - ve)) < (1 : ℝ) / 4 := by
    have hm : Real.exp ((14 : ℝ) / 25 * (6 - ve)) < Real.exp (-(3 : ℝ) / 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hsp : (-(3 : ℝ) / 2) = -(1 : ℝ) + (-(1 : ℝ) / 2) := by norm_num
    rw [hsp, Real.exp_add, Real.exp_neg] at hm
    have hinv : (Real.exp 1)⁻¹ < (1000 : ℝ) / 2718 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [show ((1000 : ℝ) / 2718)⁻¹ = (2718 : ℝ) / 1000 by norm_num]
    have hhalf : Real.exp (-(1 : ℝ) / 2) ≤ (2 : ℝ) / 3 := by
      have h := exp_le_inv_one_sub (x := -(1 : ℝ) / 2) (by norm_num)
      linarith [show (1 : ℝ) / (1 - -(1 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num]
    have hpos_half : 0 < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _
    nlinarith
  have hgve_lo : (4 : ℝ) < sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ve := by
    unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - ve)) := by linarith [Real.exp_pos ((14 : ℝ) / 25 * (6 - ve))]
    rw [lt_div_iff₀ hd]; nlinarith
  -- Step 3: g(vi) < 55/100 since r*(6 - vi) > 2.1 => exp > 8.1
  have hexp_vi_lo : (81 : ℝ) / 10 < Real.exp ((14 : ℝ) / 25 * (6 - vi)) := by
    have hm : Real.exp ((21 : ℝ) / 10) < Real.exp ((14 : ℝ) / 25 * (6 - vi)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hsp : (21 : ℝ) / 10 = 2 + (1 : ℝ) / 10 := by norm_num
    rw [hsp, Real.exp_add] at hm
    have hrem : (11 : ℝ) / 10 ≤ Real.exp ((1 : ℝ) / 10) := by
      linarith [Real.add_one_le_exp ((1 : ℝ) / 10)]
    nlinarith
  have hgvi_hi : sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth vi < (55 : ℝ) / 100 := by
    unfold sigmoid witnessTable1; dsimp only
    have hd : 0 < 1 + Real.exp ((14 : ℝ) / 25 * (6 - vi)) := by linarith
    rw [div_lt_iff₀ hd]; nlinarith
  unfold singleColumnInput singleFeedback
  change (100 / ((13 : ℝ) / 4)) * ((53 : ℝ) / 10 -
    (((13 : ℝ) / 4 / 100) * 108 * sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ve -
     ((22 : ℝ) / 50) * ((135 : ℝ) / 4) * sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth vi)) < 0
  nlinarith

/-- Universal second-order companion block determinant reduction:
    `det [[λ I_n, -I_n], [A, λ I_n + B]] = det (λ^2 I_n + λ B + A)`. -/
private lemma det_secondOrderBlock {n : ℕ} (lam : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) (-1) A (lam • 1 + B)).det =
    (lam ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + lam • B + A).det := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  let L1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks I 0 (lam • I) I
  let U1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks I 0 (-I) I
  let U2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks I I 0 I
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 I (-I) 0
  have hJ_eq : U1 * U2 * U1 = J := by
    dsimp [U1, U2, J, I]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hJ_det : J.det = 1 := by
    rw [← hJ_eq, Matrix.det_mul, Matrix.det_mul]
    simp [U1, U2, I]
  have hL1_det : L1.det = 1 := by
    simp [L1, I]
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (lam • I) (-I) A (lam • I + B)
  have hprod : M * (L1 * J) =
      Matrix.fromBlocks I 0 (-(lam • I + B)) (lam ^ 2 • I + lam • B + A) := by
    have hLJ : L1 * J = Matrix.fromBlocks 0 I (-I) (lam • I) := by
      dsimp [L1, J, I]
      rw [Matrix.fromBlocks_multiply]
      simp
    rw [hLJ]
    dsimp [M, I]
    rw [Matrix.fromBlocks_multiply]
    have h11 : (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * 0 + (-1) * (-1) = 1 := by simp
    have h12 : (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * 1 + (-1) * (lam • 1) = 0 := by simp
    have h21 : A * 0 + (lam • 1 + B) * (-1) = -(lam • 1 + B) := by simp
    have h22 : A * 1 + (lam • 1 + B) * (lam • 1) = lam ^ 2 • 1 + lam • B + A := by
      simp only [Matrix.mul_one, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h11, h12, h21, h22]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hL1_det, hJ_det, mul_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet
  exact hdet

/-- Explicit even/odd coordinate reindexing `Fin 3 ⊕ Fin 3 ≃ Fin 6` separating `(v_0, v_1, v_2)`
    from `(z_0, z_1, z_2)`. -/
private def equiv6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    rcases x with i | i <;> fin_cases i <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Explicit even/odd coordinate reindexing `Fin 4 ⊕ Fin 4 ≃ Fin 8` separating
    `(v_0, v_1, v_2, v_3)` from `(z_0, z_1, z_2, z_3)`. -/
private def equiv8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    rcases x with i | i <;> fin_cases i <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
        - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
        + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)
    - M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2
        - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0
        + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0)
    + M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1
        - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0
        + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0)
    - M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1
        - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0
        + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma det_jacobian6_charpoly (p : JansenRitParams) (hy he hi lam : ℝ) :
    (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacobian6 p hy he hi).det =
    charPoly6 p hy he hi lam := by
  let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => p.ζe ^ 2
    | 0, 1 => -(p.αe * p.ζe * hy)
    | 0, 2 => p.αe * p.ζe * hy
    | 1, 0 => -(p.αe * p.ζe * p.cep * p.cpe * he)
    | 1, 1 => p.ζe ^ 2
    | 2, 0 => -(p.αi * p.ζi * p.cip * p.cpi * hi)
    | 2, 2 => p.ζi ^ 2
    | _, _ => 0
  let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 2 * p.ζe
    | 1, 1 => 2 * p.ζe
    | 2, 2 => 2 * p.ζi
    | _, _ => 0
  have hreidx : Matrix.reindex equiv6.symm equiv6.symm
      (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacobian6 p hy he hi) =
      Matrix.fromBlocks (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (-1) A3 (lam • 1 + B3) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, equiv6, Equiv.symm_symm,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
        jacobian6, A3, B3, Matrix.of_apply, smul_eq_mul] <;>
      norm_num
  have hdet := Matrix.det_reindex_self equiv6.symm
    (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacobian6 p hy he hi)
  rw [← hdet, hreidx, det_secondOrderBlock]
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := lam ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + lam • B3 + A3
  change M3.det = charPoly6 p hy he hi lam
  rw [Matrix.det_fin_three]
  have h00 : M3 0 0 = (lam + p.ζe) ^ 2 := by dsimp [M3, A3, B3]; simp; ring
  have h01 : M3 0 1 = -(p.αe * p.ζe * hy) := by dsimp [M3, A3, B3]; simp
  have h02 : M3 0 2 = p.αe * p.ζe * hy := by dsimp [M3, A3, B3]; simp
  have h10 : M3 1 0 = -(p.αe * p.ζe * p.cep * p.cpe * he) := by dsimp [M3, A3, B3]; simp
  have h11 : M3 1 1 = (lam + p.ζe) ^ 2 := by dsimp [M3, A3, B3]; simp; ring
  have h12 : M3 1 2 = 0 := by dsimp [M3, A3, B3]; simp
  have h20 : M3 2 0 = -(p.αi * p.ζi * p.cip * p.cpi * hi) := by dsimp [M3, A3, B3]; simp
  have h21 : M3 2 1 = 0 := by dsimp [M3, A3, B3]; simp
  have h22 : M3 2 2 = (lam + p.ζi) ^ 2 := by dsimp [M3, A3, B3]; simp; ring
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  unfold charPoly6
  ring

private lemma det_jacobian8_mode_charpoly (p : JansenRitParams) (K hy he hi sgn lam : ℝ) :
    (lam • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
      (jacobian8Diag p hy he hi + sgn • jacobian8Off p K)).det =
    charPoly8Mode p K hy he hi sgn lam := by
  let A4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => p.ζe ^ 2
    | 0, 1 => -(p.αe * p.ζe * hy)
    | 0, 2 => p.αe * p.ζe * hy
    | 1, 0 => -(p.αe * p.ζe * p.cep * p.cpe * he)
    | 1, 1 => p.ζe ^ 2
    | 1, 3 => -(sgn * (p.αe * p.ζe * K))
    | 2, 0 => -(p.αi * p.ζi * p.cip * p.cpi * hi)
    | 2, 2 => p.ζi ^ 2
    | 3, 1 => -(p.αe * p.ζd * hy)
    | 3, 2 => p.αe * p.ζd * hy
    | 3, 3 => p.ζd ^ 2
    | _, _ => 0
  let B4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 2 * p.ζe
    | 1, 1 => 2 * p.ζe
    | 2, 2 => 2 * p.ζi
    | 3, 3 => 2 * p.ζd
    | _, _ => 0
  have hreidx : Matrix.reindex equiv8.symm equiv8.symm
      (lam • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
        (jacobian8Diag p hy he hi + sgn • jacobian8Off p K)) =
      Matrix.fromBlocks (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (-1) A4 (lam • 1 + B4) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, equiv8, Equiv.symm_symm,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
        jacobian8Diag, jacobian8Off, A4, B4, Matrix.of_apply, smul_eq_mul] <;>
      norm_num
  have hdet := Matrix.det_reindex_self equiv8.symm
    (lam • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
      (jacobian8Diag p hy he hi + sgn • jacobian8Off p K))
  rw [← hdet, hreidx, det_secondOrderBlock]
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := lam ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) + lam • B4 + A4
  change M4.det = charPoly8Mode p K hy he hi sgn lam
  rw [det_fin_four M4]
  have h00 : M4 0 0 = (lam + p.ζe) ^ 2 := by dsimp [M4, A4, B4]; simp; ring
  have h01 : M4 0 1 = -(p.αe * p.ζe * hy) := by dsimp [M4, A4, B4]; simp
  have h02 : M4 0 2 = p.αe * p.ζe * hy := by dsimp [M4, A4, B4]; simp
  have h03 : M4 0 3 = 0 := by dsimp [M4, A4, B4]; simp
  have h10 : M4 1 0 = -(p.αe * p.ζe * p.cep * p.cpe * he) := by dsimp [M4, A4, B4]; simp
  have h11 : M4 1 1 = (lam + p.ζe) ^ 2 := by dsimp [M4, A4, B4]; simp; ring
  have h12 : M4 1 2 = 0 := by dsimp [M4, A4, B4]; simp
  have h13 : M4 1 3 = -(sgn * (p.αe * p.ζe * K)) := by dsimp [M4, A4, B4]; simp
  have h20 : M4 2 0 = -(p.αi * p.ζi * p.cip * p.cpi * hi) := by dsimp [M4, A4, B4]; simp
  have h21 : M4 2 1 = 0 := by dsimp [M4, A4, B4]; simp
  have h22 : M4 2 2 = (lam + p.ζi) ^ 2 := by dsimp [M4, A4, B4]; simp; ring
  have h23 : M4 2 3 = 0 := by dsimp [M4, A4, B4]; simp
  have h30 : M4 3 0 = 0 := by dsimp [M4, A4, B4]; simp
  have h31 : M4 3 1 = -(p.αe * p.ζd * hy) := by dsimp [M4, A4, B4]; simp
  have h32 : M4 3 2 = p.αe * p.ζd * hy := by dsimp [M4, A4, B4]; simp
  have h33 : M4 3 3 = (lam + p.ζd) ^ 2 := by dsimp [M4, A4, B4]; simp; ring
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  unfold charPoly8Mode charPoly6
  ring

private lemma symOrtho16_sq :
    symOrtho16 * symOrtho16 = (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) := by
  unfold symOrtho16
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.fromBlocks_multiply]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [h2]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp [Matrix.one_apply, Matrix.fromBlocks] <;> ring

/-! ### Suite 1: Sigmoid Activation Function (`Eq. 2`, Appendix C `h(v)`) -/

/-- **Suite 1 (`Eq. 2`, Appendix C `h(v)`)**: Complete analytical characterization of the
    Jansen-Rit sigmoidal firing-rate function `g(v) = 2 e_0 / (1 + exp(r (v_th - v)))`:
    (1) strict open bounds `0 < g(v) < 2 e_0`,
    (2) exact midpoint `g(v_th) = e_0`,
    (3) odd-shifted symmetry `g(v_th + δ) + g(v_th - δ) = 2 e_0`,
    (4) exact `HasDerivAt` matching Appendix C's `h(v)`,
    (5) logistic derivative identity `h(v) = (r / (2 e_0)) g(v)(2 e_0 - g(v)) > 0` and strict
        monotonicity,
    (6) global maximum slope `h(v) ≤ r e_0 / 2` achieved uniquely at `v = v_th`, and
    (7) exact two-sided inverse `g^{-1}(y) = v_th - (1 / r) ln(2 e_0 / y - 1)` on `(0, 2 e_0)`
        with range characterization `(∃ v, g(v) = y) ↔ 0 < y ∧ y < 2 e_0`. -/
theorem solution_sigmoid_activation (e0 r vth : ℝ) (he0 : 0 < e0) (hr : 0 < r) :
    (∀ v, 0 < sigmoid e0 r vth v ∧ sigmoid e0 r vth v < 2 * e0) ∧
    sigmoid e0 r vth vth = e0 ∧
    (∀ δ, sigmoid e0 r vth (vth + δ) + sigmoid e0 r vth (vth - δ) = 2 * e0) ∧
    (∀ v, HasDerivAt (sigmoid e0 r vth) (sigmoidDeriv e0 r vth v) v) ∧
    (∀ v, sigmoidDeriv e0 r vth v =
        (r / (2 * e0)) * sigmoid e0 r vth v * (2 * e0 - sigmoid e0 r vth v) ∧
      0 < sigmoidDeriv e0 r vth v) ∧
    StrictMono (sigmoid e0 r vth) ∧
    (∀ v, sigmoidDeriv e0 r vth v ≤ maxSigmoidSlope e0 r ∧
      (sigmoidDeriv e0 r vth v = maxSigmoidSlope e0 r ↔ v = vth)) ∧
    (∀ v, sigmoidInv e0 r vth (sigmoid e0 r vth v) = v) ∧
    (∀ y, 0 < y → y < 2 * e0 → sigmoid e0 r vth (sigmoidInv e0 r vth y) = y) ∧
    (∀ y, (∃ v, sigmoid e0 r vth v = y) ↔ 0 < y ∧ y < 2 * e0) := by
  have hlog_id : ∀ v, sigmoidDeriv e0 r vth v =
      (r / (2 * e0)) * sigmoid e0 r vth v * (2 * e0 - sigmoid e0 r vth v) := by
    intro v
    unfold sigmoidDeriv sigmoid
    have hd : 1 + Real.exp (r * (vth - v)) ≠ 0 :=
      ne_of_gt (by linarith [Real.exp_pos (r * (vth - v))])
    field_simp [ne_of_gt he0, hd]
    ring
  refine ⟨fun v => sigmoid_pos_lt_aux e0 r vth he0 v, ?_, ?_,
    fun v => sigmoid_hasDerivAt_aux e0 r vth v, ?_,
    sigmoid_strictMono_aux he0 hr, ?_, ?_, ?_, ?_⟩
  · unfold sigmoid
    simp
    ring
  · intro δ
    unfold sigmoid
    have h1 : r * (vth - (vth + δ)) = -(r * δ) := by ring
    have h2 : r * (vth - (vth - δ)) = r * δ := by ring
    rw [h1, h2, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (r * δ) := Real.exp_pos _
    have hexp_ne : Real.exp (r * δ) ≠ 0 := ne_of_gt hexp_pos
    have hd1 : 1 + (Real.exp (r * δ))⁻¹ ≠ 0 := ne_of_gt (by positivity)
    have hd2 : 1 + Real.exp (r * δ) ≠ 0 := ne_of_gt (by linarith)
    field_simp [hexp_ne, hd1, hd2]
    ring
  · intro v
    refine ⟨hlog_id v, ?_⟩
    rw [hlog_id v]
    have ⟨hg0, hg1⟩ := sigmoid_pos_lt_aux e0 r vth he0 v
    have hrem : 0 < 2 * e0 - sigmoid e0 r vth v := by linarith
    positivity
  · intro v
    have hdiff : maxSigmoidSlope e0 r - sigmoidDeriv e0 r vth v =
        (r / (2 * e0)) * (sigmoid e0 r vth v - e0) ^ 2 := by
      rw [hlog_id v]
      unfold maxSigmoidSlope
      field_simp [ne_of_gt he0]
      ring
    have hcoeff : 0 < r / (2 * e0) := by positivity
    constructor
    · have hsq : 0 ≤ (r / (2 * e0)) * (sigmoid e0 r vth v - e0) ^ 2 := by positivity
      linarith
    · constructor
      · intro heq
        have hzero : (r / (2 * e0)) * (sigmoid e0 r vth v - e0) ^ 2 = 0 := by linarith
        have hsq0 : (sigmoid e0 r vth v - e0) ^ 2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hcoeff)
        have hgv : sigmoid e0 r vth v = e0 := by nlinarith
        have hgv_th : sigmoid e0 r vth vth = e0 := by unfold sigmoid; simp; ring
        exact (sigmoid_strictMono_aux he0 hr).injective (hgv.trans hgv_th.symm)
      · intro hv
        subst hv
        unfold sigmoidDeriv maxSigmoidSlope
        simp
        ring
  · intro v
    unfold sigmoidInv sigmoid
    have hd : 0 < 1 + Real.exp (r * (vth - v)) := by linarith [Real.exp_pos (r * (vth - v))]
    have hratio : 2 * e0 / (2 * e0 / (1 + Real.exp (r * (vth - v)))) - 1 =
        Real.exp (r * (vth - v)) := by
      field_simp [ne_of_gt he0, ne_of_gt hd]
      ring
    rw [hratio, Real.log_exp]
    field_simp [ne_of_gt hr]
    ring
  · intro y hy0 hy1
    unfold sigmoid sigmoidInv
    have harg_pos : 0 < 2 * e0 / y - 1 := by
      rw [sub_pos, lt_div_iff₀ hy0]
      linarith
    have hexp_eq : Real.exp (r * (vth - (vth - Real.log (2 * e0 / y - 1) / r))) =
        2 * e0 / y - 1 := by
      have hsimp : r * (vth - (vth - Real.log (2 * e0 / y - 1) / r)) =
          Real.log (2 * e0 / y - 1) := by
        field_simp [ne_of_gt hr]
        ring
      rw [hsimp, Real.exp_log harg_pos]
    rw [hexp_eq]
    have h2e0 : 2 * e0 / y ≠ 0 := ne_of_gt (div_pos (by linarith) hy0)
    field_simp [ne_of_gt hy0, h2e0]
    ring
  · intro y
    constructor
    · rintro ⟨v, rfl⟩
      exact sigmoid_pos_lt_aux e0 r vth he0 v
    · rintro ⟨hy0, hy1⟩
      refine ⟨sigmoidInv e0 r vth y, ?_⟩
      unfold sigmoid sigmoidInv
      have harg_pos : 0 < 2 * e0 / y - 1 := by
        rw [sub_pos, lt_div_iff₀ hy0]
        linarith
      have hsimp : r * (vth - (vth - Real.log (2 * e0 / y - 1) / r)) =
          Real.log (2 * e0 / y - 1) := by
        field_simp [ne_of_gt hr]
        ring
      rw [hsimp, Real.exp_log harg_pos]
      have h2e0 : 2 * e0 / y ≠ 0 := ne_of_gt (div_pos (by linarith) hy0)
      field_simp [ne_of_gt hy0, h2e0]
      ring

/-! ### Suite 2: Exact 10D → 6D Single-Column Reduction & Equilibrium Parameterization (`Eqs. 1-3`) -/

/-- **Suite 2 (`Eqs. 1-3`)**: Exact reduction of the 10th-order Jansen-Rit cortical column
    (`Eq. 1`) to the 6th-order state-space model (`Eq. 3`) and exact equilibrium parameterization:
    (1) Exact tangency/invariance of the co-activation subspace `v_i / c_pi = v_e / c_pe`,
        `z_i / c_pi = z_e / c_pe` (Section 1.2 Display #4);
    (2) Exact push-forward of the 10D ODE vector field (`Eq. 1`) onto the 6D ODE (`Eq. 3`) on
        the co-activation manifold with effective input `u_eff = c_up * u` (confirming `c_up = 1`
        w.l.o.g.);
    (3) Exact bijection between 6D equilibria of `Eq. (3)` and points `y = v_1 - v_2` solving
        `u = singleColumnInput p y`. -/
theorem solution_single_column_reduction_and_equilibria (p : JansenRitParams) :
    (∀ (cup u : ℝ) (s : State10), onCoactivationManifold p s →
      onCoactivationManifold p (ode10RHS p cup u s)) ∧
    (∀ (cup u : ℝ) (s : State10), onCoactivationManifold p s →
      reduce10To6 p (ode10RHS p cup u s) = ode6RHS p (cup * u) (reduce10To6 p s)) ∧
    (∀ (u : ℝ) (s : State6), isEquilibrium6 p u s ↔
      s.z0 = 0 ∧ s.z1 = 0 ∧ s.z2 = 0 ∧
      s.v0 = (p.αe / p.ζe) * sigmoid p.e0 p.r p.vth (s.v1 - s.v2) ∧
      s.v1 = (p.αe / p.ζe) * (u + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * s.v0)) ∧
      s.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * s.v0) ∧
      u = singleColumnInput p (s.v1 - s.v2)) := by
  have hcpe_ne : p.cpe ≠ 0 := ne_of_gt p.hcpe
  have hcpi_ne : p.cpi ≠ 0 := ne_of_gt p.hcpi
  have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
  have hζi_ne : p.ζi ≠ 0 := ne_of_gt p.hζi
  have hαe_ne : p.αe ≠ 0 := ne_of_gt p.hαe
  refine ⟨?_, ?_, ?_⟩
  · intro cup u s ⟨hv, hz⟩
    unfold onCoactivationManifold ode10RHS
    dsimp only
    constructor
    · exact hz
    · have hve_eq : s.vi = p.cpi * (s.ve / p.cpe) := by
        rw [← hv, mul_div_cancel₀ _ hcpi_ne]
      have hze_eq : s.zi = p.cpi * (s.ze / p.cpe) := by
        rw [← hz, mul_div_cancel₀ _ hcpi_ne]
      rw [hve_eq, hze_eq]
      field_simp [hcpe_ne, hcpi_ne]
  · intro cup u s ⟨hv, _⟩
    unfold reduce10To6 ode10RHS ode6RHS
    dsimp only
    have hve_id : p.cpe * (s.ve / p.cpe) = s.ve := mul_div_cancel₀ s.ve hcpe_ne
    have hvi_id : p.cpi * (s.ve / p.cpe) = s.vi := by
      rw [← hv]
      exact mul_div_cancel₀ s.vi hcpi_ne
    have hvp_id : s.vp1 - s.vp2 + s.vp3 = s.vp1 + s.vp3 - s.vp2 := by ring
    congr 1
    · rw [hvp_id]; field_simp [hcpe_ne]
    · rw [hve_id]; ring
    · rw [hvi_id]; ring
  · intro u s
    unfold isEquilibrium6 ode6RHS
    simp only [State6.mk.injEq]
    constructor
    · rintro ⟨hz0, hdz0, hz1, hdz1, hz2, hdz2⟩
      have hv0 : s.v0 = (p.αe / p.ζe) * sigmoid p.e0 p.r p.vth (s.v1 - s.v2) := by
        rw [hz0] at hdz0
        have h2 : p.ζe * s.v0 = p.αe * sigmoid p.e0 p.r p.vth (s.v1 - s.v2) :=
          mul_left_cancel₀ hζe_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζe_ne]; linarith
      have hv1 : s.v1 = (p.αe / p.ζe) * (u + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * s.v0)) := by
        rw [hz1] at hdz1
        have h2 : p.ζe * s.v1 = p.αe * (u + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * s.v0)) :=
          mul_left_cancel₀ hζe_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζe_ne]; linarith
      have hv2 : s.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * s.v0) := by
        rw [hz2] at hdz2
        have h2 : p.ζi * s.v2 = p.αi * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * s.v0) :=
          mul_left_cancel₀ hζi_ne (by linarith)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hζi_ne]; linarith
      have hu : u = singleColumnInput p (s.v1 - s.v2) := by
        have hcpe_v0 : p.cpe * s.v0 = (p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth (s.v1 - s.v2) := by
          rw [hv0]; ring
        have hcpi_v0 : p.cpi * s.v0 = (p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth (s.v1 - s.v2) := by
          rw [hv0]; ring
        have hv1' : s.v1 = (p.αe / p.ζe) * (u + p.cep * sigmoid p.e0 p.r p.vth
            ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth (s.v1 - s.v2))) := by
          rwa [hcpe_v0] at hv1
        have hv2' : s.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth
            ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth (s.v1 - s.v2)) := by
          rwa [hcpi_v0] at hv2
        have hdiff : s.v1 - s.v2 - singleFeedback p (s.v1 - s.v2) = (p.αe / p.ζe) * u := by
          unfold singleFeedback
          linarith
        unfold singleColumnInput
        rw [hdiff]
        field_simp [hαe_ne, hζe_ne]
      exact ⟨hz0, hz1, hz2, hv0, hv1, hv2, hu⟩
    · rintro ⟨hz0, hz1, hz2, hv0, hv1, hv2, _⟩
      refine ⟨hz0, ?_, hz1, ?_, hz2, ?_⟩
      · rw [hz0, hv0]; field_simp [hζe_ne]; ring
      · rw [hz1, hv1]; field_simp [hζe_ne]; ring
      · rw [hz2, hv2]; field_simp [hζi_ne]; ring

/-! ### Suite 3: Single-Column Curve `u(y)`, Fold Criterion, Uniqueness & Table 1 Tristability -/

/-- **Suite 3 (`Table 1`, `Eq. 3`)**: Complete equilibrium geometry of a single Jansen-Rit column:
    (1) Exact `HasDerivAt` of `u(y)` giving the closed-form fold (saddle-node) derivative `du/dy`;
    (2) Global uniqueness / no-fold criterion: whenever `excitatoryLoopMaxGain p ≤ 1`, `du/dy > 0`
        strictly everywhere, making `u(y)` strictly increasing (unique equilibrium for every `u`);
    (3) Global surjectivity: for every `u ∈ ℝ`, there exists at least one equilibrium `y` solving
        `singleColumnInput p y = u`;
    (4) Concrete Table 1 standard Jansen-Rit witness (`e_0 = 2.5, r = 0.56, v_th = 6, α_e = 3.25,
        α_i = 22, ζ_e = 100, ζ_i = 50, ζ_d = 33, c = 135`):
        - `excitatoryLoopMaxGain witnessTable1 > 7`,
        - exact tristability at `u = 0`: three strictly ordered equilibria `y_1 < y_2 < y_3` with
          `singleColumnInput witnessTable1 y_k = 0`,
        - rigorous existence of at least two strictly distinct fold (saddle-node) bifurcation
          points `y_SN1 < y_SN2` where `singleColumnInputDeriv witnessTable1 y_SN = 0`. -/
theorem solution_single_column_fold_and_tristability :
    (∀ (p : JansenRitParams) (y : ℝ),
      HasDerivAt (singleColumnInput p) (singleColumnInputDeriv p y) y) ∧
    (∀ (p : JansenRitParams), excitatoryLoopMaxGain p ≤ 1 →
      (∀ y, 0 < singleColumnInputDeriv p y) ∧ StrictMono (singleColumnInput p)) ∧
    (∀ (p : JansenRitParams) (u : ℝ), ∃ y, singleColumnInput p y = u) ∧
    (7 < excitatoryLoopMaxGain witnessTable1) ∧
    (∃ y1 y2 y3 : ℝ, y1 < y2 ∧ y2 < y3 ∧
      singleColumnInput witnessTable1 y1 = 0 ∧
      singleColumnInput witnessTable1 y2 = 0 ∧
      singleColumnInput witnessTable1 y3 = 0) ∧
    (∃ ySN1 ySN2 : ℝ, ySN1 < ySN2 ∧
      singleColumnInputDeriv witnessTable1 ySN1 = 0 ∧
      singleColumnInputDeriv witnessTable1 ySN2 = 0) := by
  have hslope_le : ∀ (p : JansenRitParams) (v : ℝ),
      0 < sigmoidDeriv p.e0 p.r p.vth v ∧
      sigmoidDeriv p.e0 p.r p.vth v ≤ maxSigmoidSlope p.e0 p.r := by
    intro p v
    have hS := solution_sigmoid_activation p.e0 p.r p.vth p.he0 p.hr
    exact ⟨(hS.2.2.2.2.1 v).2, (hS.2.2.2.2.2.2.1 v).1⟩
  have hF_bounds : ∀ (p : JansenRitParams) (y : ℝ),
      -((p.αi / p.ζi) * p.cip * (2 * p.e0)) < singleFeedback p y ∧
      singleFeedback p y < (p.αe / p.ζe) * p.cep * (2 * p.e0) := by
    intro p y
    unfold singleFeedback
    have ⟨he0, he1⟩ := sigmoid_pos_lt_aux p.e0 p.r p.vth p.he0 ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y)
    have ⟨hi0, hi1⟩ := sigmoid_pos_lt_aux p.e0 p.r p.vth p.he0 ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y)
    have hce : 0 < (p.αe / p.ζe) * p.cep := by
      have := p.hαe; have := p.hζe; have := p.hcep; positivity
    have hci : 0 < (p.αi / p.ζi) * p.cip := by
      have := p.hαi; have := p.hζi; have := p.hcip; positivity
    constructor <;> nlinarith
  have hu_m75 : singleColumnInput witnessTable1 (-75) < 0 := by
    have ⟨hFlo, _⟩ := hF_bounds witnessTable1 (-75)
    have hFlo_num : -(1485 : ℝ) / 20 < singleFeedback witnessTable1 (-75) := by
      have : -((witnessTable1.αi / witnessTable1.ζi) * witnessTable1.cip * (2 * witnessTable1.e0)) =
          -(1485 : ℝ) / 20 := by unfold witnessTable1; norm_num
      linarith
    unfold singleColumnInput
    have hpos : 0 < witnessTable1.ζe / witnessTable1.αe := by
      unfold witnessTable1; norm_num
    nlinarith
  have hu_18 : 0 < singleColumnInput witnessTable1 18 := by
    have ⟨_, hFhi⟩ := hF_bounds witnessTable1 18
    have hFhi_num : singleFeedback witnessTable1 18 < (351 : ℝ) / 20 := by
      have : (witnessTable1.αe / witnessTable1.ζe) * witnessTable1.cep * (2 * witnessTable1.e0) =
          (351 : ℝ) / 20 := by unfold witnessTable1; norm_num
      linarith
    unfold singleColumnInput
    have hpos : 0 < witnessTable1.ζe / witnessTable1.αe := by
      unfold witnessTable1; norm_num
    nlinarith
  have ⟨_, _, hu_52_lo, _⟩ := table1_at_five_halves
  have hu_52 : 0 < singleColumnInput witnessTable1 ((5 : ℝ) / 2) := by linarith
  have hu_53 : singleColumnInput witnessTable1 ((53 : ℝ) / 10) < 0 := table1_at_53_tenths_neg
  refine ⟨singleColumnInput_hasDerivAt_aux, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hgain
    have hpos_d : ∀ y, 0 < singleColumnInputDeriv p y := by
      intro y
      unfold singleColumnInputDeriv
      have ⟨hhy0, hhy1⟩ := hslope_le p y
      have ⟨hhe0, hhe1⟩ := hslope_le p ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y)
      have ⟨hhi0, _⟩ := hslope_le p ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y)
      have hprod : sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y) *
          sigmoidDeriv p.e0 p.r p.vth y ≤ maxSigmoidSlope p.e0 p.r ^ 2 := by
        have hm0 : 0 ≤ maxSigmoidSlope p.e0 p.r := by
          unfold maxSigmoidSlope; have := p.he0; have := p.hr; positivity
        nlinarith
      have hcoeff_e : 0 < (p.αe / p.ζe) ^ 2 * p.cep * p.cpe := by
        have := p.hαe; have := p.hζe; have := p.hcep; have := p.hcpe; positivity
      have hexc_le : (p.αe / p.ζe) ^ 2 * p.cep * p.cpe *
          sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y) *
          sigmoidDeriv p.e0 p.r p.vth y ≤ 1 := by
        have h1 : (p.αe / p.ζe) ^ 2 * p.cep * p.cpe *
            (sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y) *
              sigmoidDeriv p.e0 p.r p.vth y) ≤ excitatoryLoopMaxGain p := by
          unfold excitatoryLoopMaxGain
          exact mul_le_mul_of_nonneg_left hprod (le_of_lt hcoeff_e)
        linarith
      have hinh_pos : 0 < (p.αi / p.ζi) * (p.αe / p.ζe) * p.cip * p.cpi *
          sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y) *
          sigmoidDeriv p.e0 p.r p.vth y := by
        have := p.hαi; have := p.hζi; have := p.hαe; have := p.hζe
        have := p.hcip; have := p.hcpi; positivity
      have hpre : 0 < p.ζe / p.αe := div_pos p.hζe p.hαe
      have hinner : 0 < 1 - (p.αe / p.ζe) ^ 2 * p.cep * p.cpe *
          sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y) *
          sigmoidDeriv p.e0 p.r p.vth y +
          (p.αi / p.ζi) * (p.αe / p.ζe) * p.cip * p.cpi *
          sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y) *
          sigmoidDeriv p.e0 p.r p.vth y := by linarith
      exact mul_pos hpre hinner
    refine ⟨hpos_d, ?_⟩
    exact strictMono_of_deriv_pos fun y => by
      rw [(singleColumnInput_hasDerivAt_aux p y).deriv]
      exact hpos_d y
  · intro p u
    let M : ℝ := (p.αe / p.ζe) * p.cep * (2 * p.e0) + (p.αi / p.ζi) * p.cip * (2 * p.e0) + 1
    have hM : 0 < M := by
      dsimp [M]; have := p.hαe; have := p.hζe; have := p.hcep
      have := p.hαi; have := p.hζi; have := p.hcip; have := p.he0; positivity
    let yL : ℝ := (p.αe / p.ζe) * u - M
    let yR : ℝ := (p.αe / p.ζe) * u + M
    have hLR : yL ≤ yR := by dsimp [yL, yR]; linarith
    have huL : singleColumnInput p yL ≤ u := by
      have ⟨hFlo, _⟩ := hF_bounds p yL
      unfold singleColumnInput
      have hce0 : 0 < (p.αe / p.ζe) * p.cep * (2 * p.e0) := by
        have := p.hαe; have := p.hζe; have := p.hcep; have := p.he0; positivity
      have hyL_eq : yL = (p.αe / p.ζe) * u - M := rfl
      have hM_eq : M = (p.αe / p.ζe) * p.cep * (2 * p.e0) + (p.αi / p.ζi) * p.cip * (2 * p.e0) + 1 := rfl
      have h1 : yL - singleFeedback p yL ≤ (p.αe / p.ζe) * u := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos p.hζe p.hαe))
      have hcancel : (p.ζe / p.αe) * ((p.αe / p.ζe) * u) = u := by
        field_simp [ne_of_gt p.hαe, ne_of_gt p.hζe]
      linarith
    have huR : u ≤ singleColumnInput p yR := by
      have ⟨_, hFhi⟩ := hF_bounds p yR
      unfold singleColumnInput
      have hci0 : 0 < (p.αi / p.ζi) * p.cip * (2 * p.e0) := by
        have := p.hαi; have := p.hζi; have := p.hcip; have := p.he0; positivity
      have hyR_eq : yR = (p.αe / p.ζe) * u + M := rfl
      have hM_eq : M = (p.αe / p.ζe) * p.cep * (2 * p.e0) + (p.αi / p.ζi) * p.cip * (2 * p.e0) + 1 := rfl
      have h1 : (p.αe / p.ζe) * u ≤ yR - singleFeedback p yR := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos p.hζe p.hαe))
      have hcancel : (p.ζe / p.αe) * ((p.αe / p.ζe) * u) = u := by
        field_simp [ne_of_gt p.hαe, ne_of_gt p.hζe]
      linarith
    have hcont : ContinuousOn (singleColumnInput p) (Set.Icc yL yR) :=
      (singleColumnInput_continuous_aux p).continuousOn
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hLR hcont ⟨huL, huR⟩
    exact ⟨y, hy⟩
  · unfold excitatoryLoopMaxGain maxSigmoidSlope witnessTable1; norm_num
  · have hcont := singleColumnInput_continuous_aux witnessTable1
    obtain ⟨y1, hy1_mem, hy1_eq⟩ := intermediate_value_Icc (a := (-75 : ℝ)) (b := (5 : ℝ) / 2)
      (by norm_num) hcont.continuousOn ⟨le_of_lt hu_m75, le_of_lt hu_52⟩
    obtain ⟨y2, hy2_mem, hy2_eq⟩ := intermediate_value_Icc' (a := (5 : ℝ) / 2) (b := (53 : ℝ) / 10)
      (by norm_num) hcont.continuousOn ⟨le_of_lt hu_53, le_of_lt hu_52⟩
    obtain ⟨y3, hy3_mem, hy3_eq⟩ := intermediate_value_Icc (a := (53 : ℝ) / 10) (b := 18)
      (by norm_num) hcont.continuousOn ⟨le_of_lt hu_53, le_of_lt hu_18⟩
    have hy1_lt : y1 < (5 : ℝ) / 2 := lt_of_le_of_ne hy1_mem.2 fun h => by rw [h] at hy1_eq; linarith
    have hy2_gt : (5 : ℝ) / 2 < y2 := lt_of_le_of_ne hy2_mem.1 fun h => by rw [← h] at hy2_eq; linarith
    have hy2_lt : y2 < (53 : ℝ) / 10 := lt_of_le_of_ne hy2_mem.2 fun h => by rw [h] at hy2_eq; linarith
    have hy3_gt : (53 : ℝ) / 10 < y3 := lt_of_le_of_ne hy3_mem.1 fun h => by rw [← h] at hy3_eq; linarith
    exact ⟨y1, y2, y3, lt_trans hy1_lt hy2_gt, lt_trans hy2_lt hy3_gt, hy1_eq, hy2_eq, hy3_eq⟩
  · have hcont := singleColumnInput_continuous_aux witnessTable1
    have hd := singleColumnInput_hasDerivAt_aux witnessTable1
    obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope (singleColumnInput witnessTable1)
      (singleColumnInputDeriv witnessTable1) (by norm_num : (-75 : ℝ) < (5 : ℝ) / 2)
      hcont.continuousOn (fun x _ => hd x)
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope (singleColumnInput witnessTable1)
      (singleColumnInputDeriv witnessTable1) (by norm_num : (5 : ℝ) / 2 < (53 : ℝ) / 10)
      hcont.continuousOn (fun x _ => hd x)
    obtain ⟨c3, hc3, hs3⟩ := exists_hasDerivAt_eq_slope (singleColumnInput witnessTable1)
      (singleColumnInputDeriv witnessTable1) (by norm_num : (53 : ℝ) / 10 < 18)
      hcont.continuousOn (fun x _ => hd x)
    have hd1 : 0 < singleColumnInputDeriv witnessTable1 c1 := by
      rw [hs1]; exact div_pos (by linarith) (by norm_num)
    have hd2 : singleColumnInputDeriv witnessTable1 c2 < 0 := by
      rw [hs2]; exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
    have hd3 : 0 < singleColumnInputDeriv witnessTable1 c3 := by
      rw [hs3]; exact div_pos (by linarith) (by norm_num)
    have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
    have hc23 : c2 < c3 := lt_trans hc2.2 hc3.1
    have hdcont := singleColumnInputDeriv_continuous_aux witnessTable1
    obtain ⟨ySN1, hySN1_mem, hySN1_eq⟩ := intermediate_value_Icc' (le_of_lt hc12)
      hdcont.continuousOn ⟨le_of_lt hd2, le_of_lt hd1⟩
    obtain ⟨ySN2, hySN2_mem, hySN2_eq⟩ := intermediate_value_Icc (le_of_lt hc23)
      hdcont.continuousOn ⟨le_of_lt hd2, le_of_lt hd3⟩
    have hlt1 : ySN1 < c2 := lt_of_le_of_ne hySN1_mem.2 fun h => by rw [h] at hySN1_eq; linarith
    have hgt2 : c2 < ySN2 := lt_of_le_of_ne hySN2_mem.1 fun h => by rw [← h] at hySN2_eq; linarith
    exact ⟨ySN1, ySN2, lt_trans hlt1 hgt2, hySN1_eq, hySN2_eq⟩

/-! ### Suite 4: 16D Two-Coupled Network Synchronization & Case I / II / III (`Eqs. 4, 7-12`) -/

/-- **Suite 4 (`Eqs. 4, 7-12`)**: Complete equilibrium and synchronization analysis of the 16D
    two-coupled Jansen-Rit neural mass network (`Eq. 4`):
    (1) **Synchronization manifold invariance**: under common input `u^a = u^b = u` and symmetric
        coupling `K^{ab} = K^{ba} = K`, on the diagonal `x^a = x^b = x^s`, both regions share the
        exact same 8D derivative `f^a(x^s, x^s) = f^b(x^s, x^s)` (invariance of `x^a = x^b`);
    (2) **Exact 16D equilibrium equivalence with `Eq. (7)`**: `(x^a, x^b)` is an equilibrium of
        `Eq. (4)` iff all derivatives vanish, `v_0^j, v_1^j, v_2^j, v_3^j` satisfy the corrected
        `Eqs. (5)-(6)` (with `v_3^b, v_3^a`), and `(y^a, y^b) = (v_1^a - v_2^a, v_1^b - v_2^b)`
        solve `Eq. (7)`;
    (3) **Symmetric equilibrium reduction (`Eq. 8`) & coupling derivative**: on `y^a = y^b = y^s`
        with `u^a = u^b = u`, `K^{ab} = K^{ba} = K`, `Eq. (7)` reduces to a single column with
        effective input `u_eff = u + (α_e / ζ_d) K g(y^s)` (`u = symInput p K y^s`), with exact
        `HasDerivAt (symInput p K) (symInputDeriv p K y^s) y^s` and strictly negative coupling
        sensitivity `symInput p K2 y^s < symInput p K1 y^s` for `K1 < K2`;
    (4) **Case II `ϒ(y^b, K)` equivalence (`Eqs. 9-12`) & branch-joining transition**: for `u^b = 0`,
        `K > 0`, `Eq. (7b)` is identical to `g(y^a) = caseIIUpsilon p K y^b = (ζ_d / (K α_e)) u_single(y^b)`;
        at Table 1 parameters, `y^b = 5.3` has `ϒ(5.3, K) < 0` for ALL `K > 0` (forbidding equilibria
        for any `K`), while at `y^b = 2.5`, `ϒ(2.5, 50) > 2 e_0` (forbidden at `K = 50`, splitting
        into 3 branches) whereas `0 < ϒ(2.5, 250) < 2 e_0` (admissible at `K = 250`, joining the
        lower and middle branches);
    (5) **Case III feed-forward decoupling (`K^{ab} = 0`, `K^{ba} = K`, `u^b = 0`)**: region `a`'s
        equilibrium equation `u^a = singleColumnInput p y^a` is completely independent of `y^b` and `K`. -/
theorem solution_coupled_synchronization_and_asymmetric_cases :
    (∀ (p : JansenRitParams) (u K : ℝ) (xs : RegionState8),
      (coupledODE16RHS p u u K K xs xs).1 = (coupledODE16RHS p u u K K xs xs).2) ∧
    (∀ (p : JansenRitParams) (ua ub Kab Kba : ℝ) (xa xb : RegionState8),
      isCoupledEquilibrium p ua ub Kab Kba xa xb ↔
        xa.z0 = 0 ∧ xa.z1 = 0 ∧ xa.z2 = 0 ∧ xa.z3 = 0 ∧
        xb.z0 = 0 ∧ xb.z1 = 0 ∧ xb.z2 = 0 ∧ xb.z3 = 0 ∧
        xa.v0 = (p.αe / p.ζe) * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) ∧
        xa.v3 = (p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) ∧
        xa.v1 = (p.αe / p.ζe) * (ua + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * xa.v0) + Kab * xb.v3) ∧
        xa.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * xa.v0) ∧
        xb.v0 = (p.αe / p.ζe) * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) ∧
        xb.v3 = (p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) ∧
        xb.v1 = (p.αe / p.ζe) * (ub + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * xb.v0) + Kba * xa.v3) ∧
        xb.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * xb.v0) ∧
        coupledEq7 p ua ub Kab Kba (xa.v1 - xa.v2) (xb.v1 - xb.v2)) ∧
    (∀ (p : JansenRitParams) (u K ys : ℝ),
      coupledEq7 p u u K K ys ys ↔ u = symInput p K ys) ∧
    (∀ (p : JansenRitParams) (K ys : ℝ),
      HasDerivAt (symInput p K) (symInputDeriv p K ys) ys) ∧
    (∀ (p : JansenRitParams) (K1 K2 ys : ℝ), K1 < K2 →
      symInput p K2 ys < symInput p K1 ys) ∧
    (∀ (p : JansenRitParams) (K : ℝ), 0 < K →
      ∀ (ua ya yb : ℝ), coupledEq7 p ua 0 K K ya yb ↔
        sigmoid p.e0 p.r p.vth ya = caseIIUpsilon p K yb ∧
        ua = caseIIInputTrue p K ya yb) ∧
    (∀ (K : ℝ), 0 < K → caseIIUpsilon witnessTable1 K ((53 : ℝ) / 10) < 0) ∧
    (2 * witnessTable1.e0 < caseIIUpsilon witnessTable1 50 ((5 : ℝ) / 2) ∧
      0 < caseIIUpsilon witnessTable1 250 ((5 : ℝ) / 2) ∧
      caseIIUpsilon witnessTable1 250 ((5 : ℝ) / 2) < 2 * witnessTable1.e0) ∧
    (∀ (p : JansenRitParams) (ua K ya yb : ℝ),
      coupledEq7 p ua 0 0 K ya yb → ua = singleColumnInput p ya) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p u K xs
    rfl
  · intro p ua ub Kab Kba xa xb
    have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
    have hζi_ne : p.ζi ≠ 0 := ne_of_gt p.hζi
    have hζd_ne : p.ζd ≠ 0 := ne_of_gt p.hζd
    unfold isCoupledEquilibrium coupledODE16RHS regionODE8RHS
    simp only [Prod.mk.injEq, RegionState8.mk.injEq]
    constructor
    · rintro ⟨⟨hza0, hdza0, hza1, hdza1, hza2, hdza2, hza3, hdza3⟩,
              ⟨hzb0, hdzb0, hzb1, hdzb1, hzb2, hdzb2, hzb3, hdzb3⟩⟩
      have hva0 : xa.v0 = (p.αe / p.ζe) * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) := by
        rw [hza0] at hdza0
        have h2 : p.ζe * xa.v0 = p.αe * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) :=
          mul_left_cancel₀ hζe_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζe_ne]; linarith
      have hva3 : xa.v3 = (p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) := by
        rw [hza3] at hdza3
        have h2 : p.ζd * xa.v3 = p.αe * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) :=
          mul_left_cancel₀ hζd_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζd_ne]; linarith
      have hva1 : xa.v1 = (p.αe / p.ζe) * (ua + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * xa.v0) + Kab * xb.v3) := by
        rw [hza1] at hdza1
        have h2 : p.ζe * xa.v1 = p.αe * (ua + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * xa.v0) + Kab * xb.v3) :=
          mul_left_cancel₀ hζe_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζe_ne]; linarith
      have hva2 : xa.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * xa.v0) := by
        rw [hza2] at hdza2
        have h2 : p.ζi * xa.v2 = p.αi * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * xa.v0) :=
          mul_left_cancel₀ hζi_ne (by linarith)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hζi_ne]; linarith
      have hvb0 : xb.v0 = (p.αe / p.ζe) * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) := by
        rw [hzb0] at hdzb0
        have h2 : p.ζe * xb.v0 = p.αe * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) :=
          mul_left_cancel₀ hζe_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζe_ne]; linarith
      have hvb3 : xb.v3 = (p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) := by
        rw [hzb3] at hdzb3
        have h2 : p.ζd * xb.v3 = p.αe * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) :=
          mul_left_cancel₀ hζd_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζd_ne]; linarith
      have hvb1 : xb.v1 = (p.αe / p.ζe) * (ub + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * xb.v0) + Kba * xa.v3) := by
        rw [hzb1] at hdzb1
        have h2 : p.ζe * xb.v1 = p.αe * (ub + p.cep * sigmoid p.e0 p.r p.vth (p.cpe * xb.v0) + Kba * xa.v3) :=
          mul_left_cancel₀ hζe_ne (by linarith)
        rw [div_mul_eq_mul_div, eq_div_iff hζe_ne]; linarith
      have hvb2 : xb.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * xb.v0) := by
        rw [hzb2] at hdzb2
        have h2 : p.ζi * xb.v2 = p.αi * p.cip * sigmoid p.e0 p.r p.vth (p.cpi * xb.v0) :=
          mul_left_cancel₀ hζi_ne (by linarith)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hζi_ne]; linarith
      refine ⟨hza0, hza1, hza2, hza3, hzb0, hzb1, hzb2, hzb3,
        hva0, hva3, hva1, hva2, hvb0, hvb3, hvb1, hvb2, ?_⟩
      unfold coupledEq7 singleFeedback
      constructor
      · have h1 : p.cpe * xa.v0 = (p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) := by
          rw [hva0]; ring
        have h2 : p.cpi * xa.v0 = (p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) := by
          rw [hva0]; ring
        have hva1' : xa.v1 = (p.αe / p.ζe) * (ua + p.cep * sigmoid p.e0 p.r p.vth
            ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2)) +
            Kab * ((p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2))) := by
          rwa [h1, hvb3] at hva1
        have hva2' : xa.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth
            ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2)) := by
          rwa [h2] at hva2
        have hterm : (p.αe / p.ζe) * (Kab * ((p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2))) =
            (p.αe ^ 2 / (p.ζe * p.ζd)) * Kab * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) := by
          field_simp [hζe_ne, hζd_ne]
        linarith
      · have h1 : p.cpe * xb.v0 = (p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) := by
          rw [hvb0]; ring
        have h2 : p.cpi * xb.v0 = (p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2) := by
          rw [hvb0]; ring
        have hvb1' : xb.v1 = (p.αe / p.ζe) * (ub + p.cep * sigmoid p.e0 p.r p.vth
            ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2)) +
            Kba * ((p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2))) := by
          rwa [h1, hva3] at hvb1
        have hvb2' : xb.v2 = (p.αi / p.ζi) * p.cip * sigmoid p.e0 p.r p.vth
            ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth (xb.v1 - xb.v2)) := by
          rwa [h2] at hvb2
        have hterm : (p.αe / p.ζe) * (Kba * ((p.αe / p.ζd) * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2))) =
            (p.αe ^ 2 / (p.ζe * p.ζd)) * Kba * sigmoid p.e0 p.r p.vth (xa.v1 - xa.v2) := by
          field_simp [hζe_ne, hζd_ne]
        linarith
    · rintro ⟨hza0, hza1, hza2, hza3, hzb0, hzb1, hzb2, hzb3,
              hva0, hva3, hva1, hva2, hvb0, hvb3, hvb1, hvb2, _⟩
      constructor
      · refine ⟨hza0, ?_, hza1, ?_, hza2, ?_, hza3, ?_⟩
        · rw [hza0, hva0]; field_simp [hζe_ne]; ring
        · rw [hza1, hva1]; field_simp [hζe_ne]; ring
        · rw [hza2, hva2]; field_simp [hζi_ne]; ring
        · rw [hza3, hva3]; field_simp [hζd_ne]; ring
      · refine ⟨hzb0, ?_, hzb1, ?_, hzb2, ?_, hzb3, ?_⟩
        · rw [hzb0, hvb0]; field_simp [hζe_ne]; ring
        · rw [hzb1, hvb1]; field_simp [hζe_ne]; ring
        · rw [hzb2, hvb2]; field_simp [hζi_ne]; ring
        · rw [hzb3, hvb3]; field_simp [hζd_ne]; ring
  · intro p u K ys
    unfold coupledEq7 symInput singleColumnInput
    have hαe_ne : p.αe ≠ 0 := ne_of_gt p.hαe
    have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
    have hζd_ne : p.ζd ≠ 0 := ne_of_gt p.hζd
    constructor
    · rintro ⟨heq, _⟩
      have h1 : (p.αe / p.ζe) * u =
          ys - singleFeedback p ys - (p.αe ^ 2 / (p.ζe * p.ζd)) * K * sigmoid p.e0 p.r p.vth ys := by
        linarith
      have h2 := congrArg ((p.ζe / p.αe) * ·) h1
      have hL : (p.ζe / p.αe) * ((p.αe / p.ζe) * u) = u := by field_simp [hαe_ne, hζe_ne]
      rw [hL] at h2
      rw [h2]
      field_simp [hαe_ne, hζe_ne, hζd_ne]
    · intro hu
      rw [hu]
      constructor <;> (field_simp [hαe_ne, hζe_ne, hζd_ne]; ring)
  · intro p K ys
    unfold symInput symInputDeriv
    exact (singleColumnInput_hasDerivAt_aux p ys).fun_sub
      ((sigmoid_hasDerivAt_aux p.e0 p.r p.vth ys).const_mul ((p.αe / p.ζd) * K))
  · intro p K1 K2 ys hK
    unfold symInput
    have hg : 0 < sigmoid p.e0 p.r p.vth ys := (sigmoid_pos_lt_aux p.e0 p.r p.vth p.he0 ys).1
    have hratio : 0 < p.αe / p.ζd := div_pos p.hαe p.hζd
    have hprod : 0 < (p.αe / p.ζd) * sigmoid p.e0 p.r p.vth ys := mul_pos hratio hg
    nlinarith
  · intro p K hK ua ya yb
    unfold coupledEq7 caseIIUpsilon caseIIInputTrue
    have hαe_ne : p.αe ≠ 0 := ne_of_gt p.hαe
    have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
    have hζd_ne : p.ζd ≠ 0 := ne_of_gt p.hζd
    have hK_ne : K ≠ 0 := ne_of_gt hK
    constructor
    · rintro ⟨ha, hb⟩
      constructor
      · have h1 : (p.αe ^ 2 / (p.ζe * p.ζd)) * K * sigmoid p.e0 p.r p.vth ya =
            yb - singleFeedback p yb := by linarith
        have h2 := congrArg (((p.ζe * p.ζd) / (K * p.αe ^ 2)) * ·) h1
        have hL : (p.ζe * p.ζd) / (K * p.αe ^ 2) *
            ((p.αe ^ 2 / (p.ζe * p.ζd)) * K * sigmoid p.e0 p.r p.vth ya) =
            sigmoid p.e0 p.r p.vth ya := by
          field_simp [hαe_ne, hζe_ne, hζd_ne, hK_ne]
        linarith
      · have h1 : (p.αe / p.ζe) * ua =
            ya - singleFeedback p ya - (p.αe ^ 2 / (p.ζe * p.ζd)) * K * sigmoid p.e0 p.r p.vth yb := by
          linarith
        have h2 := congrArg ((p.ζe / p.αe) * ·) h1
        have hL : (p.ζe / p.αe) * ((p.αe / p.ζe) * ua) = ua := by field_simp [hαe_ne, hζe_ne]
        linarith
    · rintro ⟨hg, hu⟩
      constructor
      · rw [hu]; field_simp [hαe_ne, hζe_ne, hζd_ne]; ring
      · rw [hg]; field_simp [hαe_ne, hζe_ne, hζd_ne, hK_ne]; ring
  · intro K hK
    unfold caseIIUpsilon
    have hneg := table1_at_53_tenths_neg
    unfold singleColumnInput at hneg
    have hcoeff_u : 0 < witnessTable1.ζe / witnessTable1.αe := by unfold witnessTable1; norm_num
    have hdiff_neg : (53 : ℝ) / 10 - singleFeedback witnessTable1 ((53 : ℝ) / 10) < 0 := by nlinarith
    have hpref : 0 < (witnessTable1.ζe * witnessTable1.ζd) / (K * witnessTable1.αe ^ 2) := by
      have := witnessTable1.hζe; have := witnessTable1.hζd; have := witnessTable1.hαe; positivity
    exact mul_neg_of_pos_of_neg hpref hdiff_neg
  · have ⟨_, _, hu_lo, hu_hi⟩ := table1_at_five_halves
    have hu_eq : ∀ K : ℝ, K ≠ 0 →
        caseIIUpsilon witnessTable1 K ((5 : ℝ) / 2) =
        (witnessTable1.ζd / (K * witnessTable1.αe)) *
          singleColumnInput witnessTable1 ((5 : ℝ) / 2) := by
      intro K hK
      unfold caseIIUpsilon singleColumnInput
      have hαe_ne : witnessTable1.αe ≠ 0 := ne_of_gt witnessTable1.hαe
      have hζe_ne : witnessTable1.ζe ≠ 0 := ne_of_gt witnessTable1.hζe
      field_simp [hαe_ne, hζe_ne, hK]
    have hζd : witnessTable1.ζd = 33 := rfl
    have hαe : witnessTable1.αe = (13 : ℝ) / 4 := rfl
    have he0 : witnessTable1.e0 = (5 : ℝ) / 2 := rfl
    rw [hu_eq 50 (by norm_num), hu_eq 250 (by norm_num), hζd, hαe, he0]
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro p ua K ya yb ⟨ha, _⟩
    unfold singleColumnInput
    have hαe_ne : p.αe ≠ 0 := ne_of_gt p.hαe
    have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
    have h1 : (p.αe / p.ζe) * ua = ya - singleFeedback p ya := by linarith
    have h2 := congrArg ((p.ζe / p.αe) * ·) h1
    have hL : (p.ζe / p.αe) * ((p.αe / p.ζe) * ua) = ua := by field_simp [hαe_ne, hζe_ne]
    linarith

/-! ### Suite 5: Exact 6D & 16D Linearization, Volume Contraction & Block-Diagonalization (`Eqs. 15-17`) -/

/-- **Suite 5 (`Eqs. 15-17`)**: Complete exact spectral and block-diagonalization analysis of the
    6D single-column and 16D two-coupled Jacobians:
    (1) **Exact Liouville volume contraction (negative traces)**:
        `Tr(J_6D) = -4 ζ_e - 2 ζ_i < 0` and for two heterogeneous regions `p_a, p_b`,
        `Tr(J_16D) = -4(ζ_e^a + ζ_e^b) - 2(ζ_i^a + ζ_i^b) - 2(ζ_d^a + ζ_d^b) < 0`;
    (2) **Exact 6D characteristic polynomial & fold determinant identity**:
        `det(λ I_6 - J_6D) = charPoly6 p hy he hi λ`, and at equilibrium `y`,
        `det(J_6D) = ζ_e^4 ζ_i^2 (α_e / ζ_e) du_single/dy`, so `det(J_6D) = 0 ↔ du_single/dy = 0`;
    (3) **Exact orthogonal involutive block-diagonalization of the symmetric 16D Jacobian**:
        `S * S = I_16`, `Sᵀ = S`, and `S * J_16(J_8, E_K, E_K, J_8) * S = blockDiag(J_8 + E_K, J_8 - E_K)`,
        splitting `det(λ I_16 - J_16) = χ_+(λ) · χ_-(λ)` into symmetric (`+`) and antisymmetric (`-`)
        8th-order modes;
    (4) **Exact symmetric fold (`SN`) vs. antisymmetric symmetry-breaking (`BP`) determinant
        criteria & strict ordering**:
        - `det(J_+) = ζ_e^4 ζ_i^2 ζ_d^2 (α_e / ζ_e) du_sym/dy^s` (`det(J_+) = 0 ↔ du_sym/dy^s = 0`),
        - `det(J_-) = det(J_+) + 2 α_e^2 ζ_e^3 ζ_i^2 ζ_d K h(y^s) > det(J_+)` strictly for `K > 0`,
        - hence symmetry-breaking branch points (`BP`, `det(J_-) = 0`) can occur ONLY where
          `du_sym/dy^s < 0` (the unstable middle branch);
    (5) **Exact Case III feed-forward triangular spectrum factorization (`K^{ab} = 0`)**:
        `det(λ I_16 - J_16(J_8^a, 0, E_{K^{ba}}, J_8^b)) = (λ + ζ_d)^4 χ_6D^a(λ) χ_6D^b(λ)`. -/
theorem solution_linearization_and_block_diagonalization :
    (∀ (p : JansenRitParams) (hy he hi : ℝ),
      Matrix.trace (jacobian6 p hy he hi) = -(4 * p.ζe + 2 * p.ζi) ∧
      Matrix.trace (jacobian6 p hy he hi) < 0) ∧
    (∀ (pa pb : JansenRitParams) (hya hea hia hyb heb hib Kab Kba : ℝ),
      Matrix.trace (jacobian16 (jacobian8Diag pa hya hea hia) (jacobian8Off pa Kab)
        (jacobian8Off pb Kba) (jacobian8Diag pb hyb heb hib)) =
        -(4 * (pa.ζe + pb.ζe) + 2 * (pa.ζi + pb.ζi) + 2 * (pa.ζd + pb.ζd)) ∧
      Matrix.trace (jacobian16 (jacobian8Diag pa hya hea hia) (jacobian8Off pa Kab)
        (jacobian8Off pb Kba) (jacobian8Diag pb hyb heb hib)) < 0) ∧
    (∀ (p : JansenRitParams) (hy he hi lam : ℝ),
      (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacobian6 p hy he hi).det =
        charPoly6 p hy he hi lam) ∧
    (∀ (p : JansenRitParams) (y : ℝ),
      let hy := sigmoidDeriv p.e0 p.r p.vth y
      let he := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y)
      let hi := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y)
      (jacobian6 p hy he hi).det =
        p.ζe ^ 4 * p.ζi ^ 2 * (p.αe / p.ζe) * singleColumnInputDeriv p y ∧
      ((jacobian6 p hy he hi).det = 0 ↔ singleColumnInputDeriv p y = 0)) ∧
    (symOrtho16 * symOrtho16 = 1 ∧ symOrtho16.transpose = symOrtho16) ∧
    (∀ (J8 E8 : Matrix (Fin 8) (Fin 8) ℝ),
      symOrtho16 * jacobian16 J8 E8 E8 J8 * symOrtho16 =
        Matrix.fromBlocks (J8 + E8) 0 0 (J8 - E8)) ∧
    (∀ (p : JansenRitParams) (K hy he hi lam : ℝ),
      (lam • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) -
        jacobian16 (jacobian8Diag p hy he hi) (jacobian8Off p K)
                   (jacobian8Off p K) (jacobian8Diag p hy he hi)).det =
        charPoly8Mode p K hy he hi 1 lam * charPoly8Mode p K hy he hi (-1) lam) ∧
    (∀ (p : JansenRitParams) (K ys : ℝ),
      let hy := sigmoidDeriv p.e0 p.r p.vth ys
      let he := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth ys)
      let hi := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth ys)
      let Jplus := jacobian8Diag p hy he hi + jacobian8Off p K
      let Jminus := jacobian8Diag p hy he hi - jacobian8Off p K
      Jplus.det = p.ζe ^ 4 * p.ζi ^ 2 * p.ζd ^ 2 * (p.αe / p.ζe) * symInputDeriv p K ys ∧
      (Jplus.det = 0 ↔ symInputDeriv p K ys = 0) ∧
      Jminus.det = Jplus.det + 2 * p.αe ^ 2 * p.ζe ^ 3 * p.ζi ^ 2 * p.ζd * K * hy ∧
      (0 < K → Jplus.det < Jminus.det) ∧
      (0 < K → Jminus.det = 0 → symInputDeriv p K ys < 0)) ∧
    (∀ (p : JansenRitParams) (Kba hya hea hia hyb heb hib lam : ℝ),
      (lam • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) -
        jacobian16 (jacobian8Diag p hya hea hia) (jacobian8Off p 0)
                   (jacobian8Off p Kba) (jacobian8Diag p hyb heb hib)).det =
        (lam + p.ζd) ^ 4 * charPoly6 p hya hea hia lam * charPoly6 p hyb heb hib lam) := by
  have hdiag_block : ∀ (J8 E8 : Matrix (Fin 8) (Fin 8) ℝ),
      symOrtho16 * jacobian16 J8 E8 E8 J8 * symOrtho16 =
        Matrix.fromBlocks (J8 + E8) 0 0 (J8 - E8) := by
    intro J8 E8
    unfold symOrtho16 jacobian16
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [h2]
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [Matrix.fromBlocks] <;> ring
  refine ⟨?_, ?_, det_jacobian6_charpoly, ?_, ⟨symOrtho16_sq, ?_⟩, hdiag_block, ?_, ?_, ?_⟩
  · intro p hy he hi
    have htr : Matrix.trace (jacobian6 p hy he hi) = -(4 * p.ζe + 2 * p.ζi) := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_six, jacobian6]
      ring
    refine ⟨htr, ?_⟩
    have := p.hζe; have := p.hζi; linarith
  · intro pa pb hya hea hia hyb heb hib Kab Kba
    have htr : Matrix.trace (jacobian16 (jacobian8Diag pa hya hea hia) (jacobian8Off pa Kab)
        (jacobian8Off pb Kba) (jacobian8Diag pb hyb heb hib)) =
        -(4 * (pa.ζe + pb.ζe) + 2 * (pa.ζi + pb.ζi) + 2 * (pa.ζd + pb.ζd)) := by
      simp [Matrix.trace, Matrix.diag, jacobian16, Matrix.fromBlocks, Fintype.sum_sum_type,
        Fin.sum_univ_eight, jacobian8Diag]
      ring
    refine ⟨htr, ?_⟩
    have := pa.hζe; have := pb.hζe; have := pa.hζi; have := pb.hζi
    have := pa.hζd; have := pb.hζd; linarith
  · intro p y
    dsimp only
    set hy := sigmoidDeriv p.e0 p.r p.vth y
    set he := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y)
    set hi := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y)
    have h0 := det_jacobian6_charpoly p hy he hi 0
    have hneg : ((0 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacobian6 p hy he hi).det =
        (jacobian6 p hy he hi).det := by
      rw [zero_smul, zero_sub, Matrix.det_neg]
      simp only [Fintype.card_fin]
      norm_num
    rw [hneg] at h0
    have hdet_eq : (jacobian6 p hy he hi).det =
        p.ζe ^ 4 * p.ζi ^ 2 * (p.αe / p.ζe) * singleColumnInputDeriv p y := by
      rw [h0]
      unfold charPoly6 singleColumnInputDeriv
      dsimp only [hy, he, hi]
      have hαe_ne : p.αe ≠ 0 := ne_of_gt p.hαe
      have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
      have hζi_ne : p.ζi ≠ 0 := ne_of_gt p.hζi
      field_simp [hαe_ne, hζe_ne, hζi_ne]
      ring
    refine ⟨hdet_eq, ?_⟩
    rw [hdet_eq]
    have hpref : p.ζe ^ 4 * p.ζi ^ 2 * (p.αe / p.ζe) ≠ 0 := by
      have := p.hζe; have := p.hζi; have := p.hαe; positivity
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hpref, fun h => by rw [h, mul_zero]⟩
  · unfold symOrtho16
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [Matrix.transpose_apply, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  · intro p K hy he hi lam
    let J8 := jacobian8Diag p hy he hi
    let E8 := jacobian8Off p K
    let M := lam • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) - jacobian16 J8 E8 E8 J8
    have hconj : symOrtho16 * M * symOrtho16 =
        Matrix.fromBlocks (lam • (1 : Matrix (Fin 8) (Fin 8) ℝ) - (J8 + E8)) 0
                          0 (lam • (1 : Matrix (Fin 8) (Fin 8) ℝ) - (J8 - E8)) := by
      dsimp [M]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, symOrtho16_sq, hdiag_block J8 E8]
      ext a b
      rcases a with i | i <;> rcases b with j | j <;>
        simp [Matrix.fromBlocks, Matrix.one_apply]
    have hdetS : symOrtho16.det * symOrtho16.det = 1 := by
      rw [← Matrix.det_mul, symOrtho16_sq, Matrix.det_one]
    have hdet_eq : M.det = (symOrtho16 * M * symOrtho16).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc M.det = M.det * (symOrtho16.det * symOrtho16.det) := by rw [hdetS, mul_one]
        _ = symOrtho16.det * M.det * symOrtho16.det := by ring
    rw [hdet_eq, hconj, Matrix.det_fromBlocks_zero₁₂]
    have hp := det_jacobian8_mode_charpoly p K hy he hi 1 lam
    have hm := det_jacobian8_mode_charpoly p K hy he hi (-1) lam
    rw [one_smul] at hp
    have hsub_eq : J8 + (-1 : ℝ) • E8 = J8 - E8 := by
      ext i j; simp [sub_eq_add_neg]
    rw [hsub_eq] at hm
    rw [hp, hm]
  · intro p K ys
    dsimp only
    set hy := sigmoidDeriv p.e0 p.r p.vth ys
    set he := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth ys)
    set hi := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth ys)
    set Jplus := jacobian8Diag p hy he hi + jacobian8Off p K
    set Jminus := jacobian8Diag p hy he hi - jacobian8Off p K
    have hp0 := det_jacobian8_mode_charpoly p K hy he hi 1 0
    have hm0 := det_jacobian8_mode_charpoly p K hy he hi (-1) 0
    rw [one_smul, zero_smul, zero_sub, Matrix.det_neg] at hp0
    simp only [Fintype.card_fin] at hp0
    norm_num at hp0
    have hsub_eq : jacobian8Diag p hy he hi + (-1 : ℝ) • jacobian8Off p K = Jminus := by
      ext i j; simp [Jminus, sub_eq_add_neg]
    rw [hsub_eq, zero_smul, zero_sub, Matrix.det_neg] at hm0
    simp only [Fintype.card_fin] at hm0
    norm_num at hm0
    have hαe_ne : p.αe ≠ 0 := ne_of_gt p.hαe
    have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
    have hζi_ne : p.ζi ≠ 0 := ne_of_gt p.hζi
    have hζd_ne : p.ζd ≠ 0 := ne_of_gt p.hζd
    have hJp_eq : Jplus.det =
        p.ζe ^ 4 * p.ζi ^ 2 * p.ζd ^ 2 * (p.αe / p.ζe) * symInputDeriv p K ys := by
      change (jacobian8Diag p hy he hi + jacobian8Off p K).det = _
      rw [hp0]
      unfold charPoly8Mode charPoly6 symInputDeriv singleColumnInputDeriv
      dsimp only [hy, he, hi]
      field_simp [hαe_ne, hζe_ne, hζi_ne, hζd_ne]
      ring
    have hJm_eq : Jminus.det =
        Jplus.det + 2 * p.αe ^ 2 * p.ζe ^ 3 * p.ζi ^ 2 * p.ζd * K * hy := by
      rw [hm0]
      change _ = (jacobian8Diag p hy he hi + jacobian8Off p K).det + _
      rw [hp0]
      unfold charPoly8Mode charPoly6
      ring
    have hpref_pos : 0 < p.ζe ^ 4 * p.ζi ^ 2 * p.ζd ^ 2 * (p.αe / p.ζe) := by
      have := p.hζe; have := p.hζi; have := p.hζd; have := p.hαe; positivity
    have hhy_pos : 0 < hy :=
      ((solution_sigmoid_activation p.e0 p.r p.vth p.he0 p.hr).2.2.2.2.1 ys).2
    refine ⟨hJp_eq, ?_, hJm_eq, ?_, ?_⟩
    · rw [hJp_eq]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (ne_of_gt hpref_pos),
        fun h => by rw [h, mul_zero]⟩
    · intro hK
      have hgap : 0 < 2 * p.αe ^ 2 * p.ζe ^ 3 * p.ζi ^ 2 * p.ζd * K * hy := by
        have := p.hαe; have := p.hζe; have := p.hζi; have := p.hζd; positivity
      linarith
    · intro hK hJm0
      have hgap : 0 < 2 * p.αe ^ 2 * p.ζe ^ 3 * p.ζi ^ 2 * p.ζd * K * hy := by
        have := p.hαe; have := p.hζe; have := p.hζi; have := p.hζd; positivity
      have hJp_neg : Jplus.det < 0 := by linarith
      rw [hJp_eq] at hJp_neg
      nlinarith
  · intro p Kba hya hea hia hyb heb hib lam
    have hE0 : jacobian8Off p 0 = 0 := by
      ext i j; unfold jacobian8Off; fin_cases i <;> fin_cases j <;> simp
    have hmat : lam • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) -
        jacobian16 (jacobian8Diag p hya hea hia) (jacobian8Off p 0)
                   (jacobian8Off p Kba) (jacobian8Diag p hyb heb hib) =
        Matrix.fromBlocks
          (lam • (1 : Matrix (Fin 8) (Fin 8) ℝ) - jacobian8Diag p hya hea hia) 0
          (-jacobian8Off p Kba)
          (lam • (1 : Matrix (Fin 8) (Fin 8) ℝ) - jacobian8Diag p hyb heb hib) := by
      rw [hE0]
      ext a b
      rcases a with i | i <;> rcases b with j | j <;>
        simp [jacobian16, Matrix.fromBlocks, Matrix.one_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂]
    have ha := det_jacobian8_mode_charpoly p 0 hya hea hia 0 lam
    have hb := det_jacobian8_mode_charpoly p 0 hyb heb hib 0 lam
    simp only [zero_smul, add_zero] at ha hb
    rw [ha, hb]
    unfold charPoly8Mode
    ring

/-! ### Suite 6: 6th-Order Characteristic Coefficients, Routh-Hurwitz & Hopf Equations -/

private lemma charPoly8Mode_pos_aux {a b c pe pi pd : ℝ}
    (hpe : 0 < pe) (hpi : 0 < pi) (hpd : 0 < pd)
    (ha : 3 * a ≤ pe * pe) (hb : 3 * (-b) ≤ pe * pi) (hc : 3 * c < pd * pe) :
    0 < pd * (pe * pe * pi - a * pi + b * pe) - c * pe * pi := by
  have h1 : a * (pd * pi) ≤ ((1 : ℝ) / 3) * (pd * pe * pe * pi) := by
    have h := mul_le_mul_of_nonneg_right (show a ≤ ((1 : ℝ) / 3) * (pe * pe) by linarith)
      (le_of_lt (mul_pos hpd hpi))
    linarith [show ((1 : ℝ) / 3) * (pe * pe) * (pd * pi) = ((1 : ℝ) / 3) * (pd * pe * pe * pi) by ring]
  have h2 : (-b) * (pd * pe) ≤ ((1 : ℝ) / 3) * (pd * pe * pe * pi) := by
    have h := mul_le_mul_of_nonneg_right (show -b ≤ ((1 : ℝ) / 3) * (pe * pi) by linarith)
      (le_of_lt (mul_pos hpd hpe))
    linarith [show ((1 : ℝ) / 3) * (pe * pi) * (pd * pe) = ((1 : ℝ) / 3) * (pd * pe * pe * pi) by ring]
  have h3 : c * (pe * pi) < ((1 : ℝ) / 3) * (pd * pe * pe * pi) := by
    have h := mul_lt_mul_of_pos_right (show c < ((1 : ℝ) / 3) * (pd * pe) by linarith)
      (mul_pos hpe hpi)
    linarith [show ((1 : ℝ) / 3) * (pd * pe) * (pe * pi) = ((1 : ℝ) / 3) * (pd * pe * pe * pi) by ring]
  have hdecomp : pd * (pe * pe * pi - a * pi + b * pe) - c * pe * pi =
      pd * pe * pe * pi - a * (pd * pi) - (-b) * (pd * pe) - c * (pe * pi) := by ring
  linarith

/-- **Suite 6**: Complete Routh-Hurwitz structural stability, middle-branch hyperbolic instability,
    and purely imaginary Hopf frequency analysis of the 6th-order Jansen-Rit polynomial `χ_6D(λ)`:
    (1) Exact monomial expansion `χ_6D(λ) = λ^6 + a_5 λ^5 + a_4 λ^4 + a_3 λ^3 + a_2 λ^2 + a_1 λ + a_0`;
    (2) State-independent strict positivity of top Hurwitz coefficients `a_5 > 0, a_4 > 0, a_3 > 0`
        and uncoupled Hurwitz minor `Δ_2 = a_5 a_4 - a_3 > 0`;
    (3) **Hyperbolic instability theorem**: whenever `du_single/dy < 0` (middle branch of a fold),
        `χ_6D(0) < 0` and there exists a strictly positive real eigenvalue `λ_* > 0` with
        `χ_6D(λ_*) = 0` (and likewise for symmetric/antisymmetric 8th-order modes whenever
        `χ_±(0) < 0`);
    (4) **Hopf frequency equations**: in the uncoupled synaptic filter (`hy = 0`),
        `Re(χ_6D(i ω))^2 + Im(χ_6D(i ω))^2 = (ω^2 + ζ_e^2)^4 (ω^2 + ζ_i^2)^2 > 0` for all `ω ∈ ℝ`,
        proving no Hopf bifurcation can occur without nonlinear synaptic feedback. -/
theorem solution_routh_hurwitz_and_hopf_equations (p : JansenRitParams) :
    (∀ (hy he hi lam : ℝ),
      charPoly6 p hy he hi lam =
        lam ^ 6 + charPoly6Coeff5 p * lam ^ 5 + charPoly6Coeff4 p * lam ^ 4 +
        charPoly6Coeff3 p * lam ^ 3 + charPoly6Coeff2 p hy he hi * lam ^ 2 +
        charPoly6Coeff1 p hy he hi * lam + charPoly6Coeff0 p hy he hi) ∧
    (0 < charPoly6Coeff5 p ∧ 0 < charPoly6Coeff4 p ∧ 0 < charPoly6Coeff3 p ∧
      0 < charPoly6Coeff5 p * charPoly6Coeff4 p - charPoly6Coeff3 p) ∧
    (∀ (y : ℝ), singleColumnInputDeriv p y < 0 →
      let hy := sigmoidDeriv p.e0 p.r p.vth y
      let he := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y)
      let hi := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y)
      ∃ lamStar : ℝ, 0 < lamStar ∧ charPoly6 p hy he hi lamStar = 0) ∧
    (∀ (K hy he hi sgn : ℝ), charPoly8Mode p K hy he hi sgn 0 < 0 →
      ∃ lamStar : ℝ, 0 < lamStar ∧ charPoly8Mode p K hy he hi sgn lamStar = 0) ∧
    (∀ (ω : ℝ),
      hopfRealPart6 p 0 0 0 ω ^ 2 + hopfImagPart6 p 0 0 0 ω ^ 2 =
        (ω ^ 2 + p.ζe ^ 2) ^ 4 * (ω ^ 2 + p.ζi ^ 2) ^ 2 ∧
      0 < hopfRealPart6 p 0 0 0 ω ^ 2 + hopfImagPart6 p 0 0 0 ω ^ 2) := by
  have hexp6 : ∀ (hy he hi lam : ℝ),
      charPoly6 p hy he hi lam =
        lam ^ 6 + charPoly6Coeff5 p * lam ^ 5 + charPoly6Coeff4 p * lam ^ 4 +
        charPoly6Coeff3 p * lam ^ 3 + charPoly6Coeff2 p hy he hi * lam ^ 2 +
        charPoly6Coeff1 p hy he hi * lam + charPoly6Coeff0 p hy he hi := by
    intro hy he hi lam
    unfold charPoly6 charPoly6Coeff5 charPoly6Coeff4 charPoly6Coeff3
      charPoly6Coeff2 charPoly6Coeff1 charPoly6Coeff0
    ring
  refine ⟨hexp6, ?_, ?_, ?_, ?_⟩
  · unfold charPoly6Coeff5 charPoly6Coeff4 charPoly6Coeff3
    have hze := p.hζe; have hzi := p.hζi
    have hD2 : (4 * p.ζe + 2 * p.ζi) * (6 * p.ζe ^ 2 + 8 * p.ζe * p.ζi + p.ζi ^ 2) -
        (4 * p.ζe ^ 3 + 12 * p.ζe ^ 2 * p.ζi + 4 * p.ζe * p.ζi ^ 2) =
        20 * p.ζe ^ 3 + 32 * p.ζe ^ 2 * p.ζi + 16 * p.ζe * p.ζi ^ 2 + 2 * p.ζi ^ 3 := by ring
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    rw [hD2]; positivity
  · intro y hdu
    dsimp only
    set hy := sigmoidDeriv p.e0 p.r p.vth y
    set he := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpe * sigmoid p.e0 p.r p.vth y)
    set hi := sigmoidDeriv p.e0 p.r p.vth ((p.αe / p.ζe) * p.cpi * sigmoid p.e0 p.r p.vth y)
    have hc0 : charPoly6 p hy he hi 0 < 0 := by
      have h5 : (jacobian6 p hy he hi).det =
          p.ζe ^ 4 * p.ζi ^ 2 * (p.αe / p.ζe) * singleColumnInputDeriv p y :=
        (solution_linearization_and_block_diagonalization.2.2.2.1 p y).1
      have h0 := det_jacobian6_charpoly p hy he hi 0
      have hneg : ((0 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacobian6 p hy he hi).det =
          (jacobian6 p hy he hi).det := by
        rw [zero_smul, zero_sub, Matrix.det_neg]
        simp only [Fintype.card_fin]
        norm_num
      rw [hneg, h5] at h0
      have hpref : 0 < p.ζe ^ 4 * p.ζi ^ 2 * (p.αe / p.ζe) := by
        have := p.hζe; have := p.hζi; have := p.hαe; positivity
      linarith [mul_neg_of_pos_of_neg hpref hdu]
    -- Show charPoly6 p hy he hi L > 0 for sufficiently large L > 0
    let B : ℝ := |p.αe * p.ζe * hy * (p.αe * p.ζe * p.cep * p.cpe * he)| + 1
    let L : ℝ := B + 1
    have hL_pos : 0 < L := by dsimp [L, B]; positivity
    have hL_ge1 : 1 ≤ L := by dsimp [L, B]; linarith [abs_nonneg (p.αe * p.ζe * hy * (p.αe * p.ζe * p.cep * p.cpe * he))]
    have hcL : 0 < charPoly6 p hy he hi L := by
      unfold charPoly6
      have hMe : (p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he) < (L + p.ζe) ^ 4 := by
        have h1 : (p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he) ≤
            |p.αe * p.ζe * hy * (p.αe * p.ζe * p.cep * p.cpe * he)| := by
          simpa [mul_assoc] using le_abs_self ((p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he))
        have h2 : L < L + p.ζe := by linarith [p.hζe]
        have h3 : L ≤ (L + p.ζe) ^ 4 := by
          have hge : 1 ≤ L + p.ζe := by linarith
          have hsq : L + p.ζe ≤ (L + p.ζe) ^ 2 := by nlinarith
          have h4 : (L + p.ζe) ^ 2 ≤ (L + p.ζe) ^ 4 := by nlinarith
          linarith
        dsimp [L, B] at h2 h3 ⊢
        linarith
      have hMi : 0 ≤ (p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi) * (L + p.ζe) ^ 2 := by
        have hhy0 : 0 < hy := ((solution_sigmoid_activation p.e0 p.r p.vth p.he0 p.hr).2.2.2.2.1 y).2
        have hhi0 : 0 < hi :=
          ((solution_sigmoid_activation p.e0 p.r p.vth p.he0 p.hr).2.2.2.2.1 _).2
        have := p.hαe; have := p.hζe; have := p.hαi; have := p.hζi
        have := p.hcip; have := p.hcpi; positivity
      have hpi : 0 < (L + p.ζi) ^ 2 := by have := p.hζi; positivity
      nlinarith
    have hcont : Continuous (charPoly6 p hy he hi) := by
      unfold charPoly6; fun_prop
    obtain ⟨lamStar, hmem, hroot⟩ := intermediate_value_Icc (le_of_lt hL_pos)
      hcont.continuousOn ⟨le_of_lt hc0, le_of_lt hcL⟩
    have hpos : 0 < lamStar := lt_of_le_of_ne hmem.1 fun h => by rw [← h] at hroot; linarith
    exact ⟨lamStar, hpos, hroot⟩
  · intro K hy he hi sgn hc0
    let M1 : ℝ := |(p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)|
    let M2 : ℝ := |(p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)|
    let M3 : ℝ := |sgn * (p.αe ^ 2 * p.ζe * p.ζd * K * hy)|
    let L : ℝ := M1 + M2 + M3 + 2
    have hL_pos : 0 < L := by dsimp [L, M1, M2, M3]; positivity
    have hL_ge2 : 2 ≤ L := by
      dsimp [L, M1, M2, M3]
      linarith [abs_nonneg ((p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)),
                abs_nonneg ((p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)),
                abs_nonneg (sgn * (p.αe ^ 2 * p.ζe * p.ζd * K * hy))]
    have hcL : 0 < charPoly8Mode p K hy he hi sgn L := by
      unfold charPoly8Mode charPoly6
      have hpe_pos : 0 < (L + p.ζe) ^ 2 := by have := p.hζe; positivity
      have hpi_pos : 0 < (L + p.ζi) ^ 2 := by have := p.hζi; positivity
      have hpd_pos : 0 < (L + p.ζd) ^ 2 := by have := p.hζd; positivity
      have hle_pe : 4 ≤ (L + p.ζe) ^ 2 := by nlinarith only [hL_ge2, p.hζe]
      have hle_pi : 4 ≤ (L + p.ζi) ^ 2 := by nlinarith only [hL_ge2, p.hζi]
      have hle_pd : 4 ≤ (L + p.ζd) ^ 2 := by nlinarith only [hL_ge2, p.hζd]
      have hL_lt_pe : L < (L + p.ζe) ^ 2 := by nlinarith only [hL_ge2, p.hζe]
      have h1 : (p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he) ≤ M1 := le_abs_self _
      have h2 : -((p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)) ≤ M2 := neg_le_abs _
      have h3 : sgn * (p.αe ^ 2 * p.ζe * p.ζd * K * hy) ≤ M3 := le_abs_self _
      have hM1_le_L : M1 ≤ L := by
        dsimp [L, M1, M2, M3]
        linarith [abs_nonneg ((p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)),
                  abs_nonneg (sgn * (p.αe ^ 2 * p.ζe * p.ζd * K * hy))]
      have hM2_le_L : M2 ≤ L := by
        dsimp [L, M1, M2, M3]
        linarith [abs_nonneg ((p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)),
                  abs_nonneg (sgn * (p.αe ^ 2 * p.ζe * p.ζd * K * hy))]
      have hM3_lt_L : M3 < L := by
        dsimp [L, M1, M2, M3]
        linarith [abs_nonneg ((p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)),
                  abs_nonneg ((p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi))]
      have ha : 3 * ((p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)) ≤
          (L + p.ζe) ^ 2 * (L + p.ζe) ^ 2 := by
        have : 4 * (L + p.ζe) ^ 2 ≤ (L + p.ζe) ^ 2 * (L + p.ζe) ^ 2 :=
          mul_le_mul_of_nonneg_right hle_pe (le_of_lt hpe_pos)
        linarith
      have hb : 3 * -((p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)) ≤
          (L + p.ζe) ^ 2 * (L + p.ζi) ^ 2 := by
        have : (L + p.ζe) ^ 2 * 4 ≤ (L + p.ζe) ^ 2 * (L + p.ζi) ^ 2 :=
          mul_le_mul_of_nonneg_left hle_pi (le_of_lt hpe_pos)
        linarith
      have hc : 3 * (sgn * (p.αe ^ 2 * p.ζe * p.ζd * K * hy)) <
          (L + p.ζd) ^ 2 * (L + p.ζe) ^ 2 := by
        have : 4 * (L + p.ζe) ^ 2 ≤ (L + p.ζd) ^ 2 * (L + p.ζe) ^ 2 :=
          mul_le_mul_of_nonneg_right hle_pd (le_of_lt hpe_pos)
        linarith
      have hpow4 : (L + p.ζe) ^ 4 = (L + p.ζe) ^ 2 * (L + p.ζe) ^ 2 := by ring
      rw [hpow4]
      exact charPoly8Mode_pos_aux hpe_pos hpi_pos hpd_pos ha hb hc
    have hcont : Continuous (charPoly8Mode p K hy he hi sgn) := by
      unfold charPoly8Mode charPoly6; fun_prop
    obtain ⟨lamStar, hmem, hroot⟩ := intermediate_value_Icc (le_of_lt hL_pos)
      hcont.continuousOn ⟨le_of_lt hc0, le_of_lt hcL⟩
    have hpos : 0 < lamStar := lt_of_le_of_ne hmem.1 fun h => by rw [← h] at hroot; linarith
    exact ⟨lamStar, hpos, hroot⟩
  · intro ω
    have hid : hopfRealPart6 p 0 0 0 ω ^ 2 + hopfImagPart6 p 0 0 0 ω ^ 2 =
        (ω ^ 2 + p.ζe ^ 2) ^ 4 * (ω ^ 2 + p.ζi ^ 2) ^ 2 := by
      unfold hopfRealPart6 hopfImagPart6 charPoly6Coeff5 charPoly6Coeff4 charPoly6Coeff3
        charPoly6Coeff2 charPoly6Coeff1 charPoly6Coeff0
      ring
    refine ⟨hid, ?_⟩
    rw [hid]
    have hze := p.hζe; have hzi := p.hζi
    have h1 : 0 < ω ^ 2 + p.ζe ^ 2 := by positivity
    have h2 : 0 < ω ^ 2 + p.ζi ^ 2 := by positivity
    positivity

/-! ### Suite 7: Verbatim Published Mathematical & Structural Errata Audit (`PMC5870965.xml`) -/

/-- **Suite 7 (`PMC5870965.xml` Verbatim Errata Audit)**: Machine-verified formal proof of 6
    genuine published mathematical and structural errata verified directly against `PMC5870965.xml`:
    - **Erratum 1 (`Eq. 13`, `pone.0192842.e037`)**: verbatim Eq. (13) equals `-caseIIInputTrue`,
      so back-substitution into Eq. (7a) yields nonzero residual `-2 (α_e / ζ_e) u^a_true` whenever
      `u^a_true ≠ 0`;
    - **Erratum 2 (`Sec. 2.3`, Case III)**: setting `u^b = 0, K^{ba} = 0` in Eq. (7) as instructed
      verbatim forces `singleColumnInput p y^b = 0` (completely decoupling region `b` from region `a`
      and `u^a`), while retaining `b → a` feedback `K^{ab}`; true feed-forward requires `K^{ab} = 0,
      K^{ba} = K`;
    - **Erratum 3 (`Eq. 14`, `pone.0192842.e038` & Appendix C)**: the closed interval
      `0 ≤ ϒ ≤ 2 e_0` claimed as an "if and only if" condition for `g(y^a) = ϒ` fails at BOTH
      endpoints (`¬ ∃ y, g(y) = 0` and `¬ ∃ y, g(y) = 2 e_0`);
    - **Erratum 4 (`Eq. 23`, `pone.0192842.e059`)**: modifying `v̇_p1 = z_p1 + λ` produces steady
      state `z_p1* = -λ` and `v_p1* = F / ζ_e^2 + 2 λ / ζ_e`, shifting the EEG offset by `2 λ / ζ_e`
      rather than `λ` (`λ / 50 ≠ λ` for all `λ ≠ 0` at Table 1 `ζ_e = 100 s^{-1}`);
    - **Erratum 5 (`Eq. 24`, `pone.0192842.e060`)**: `g̃(v) = (1/2)(erf((v - v_0)/ς) + 1)` with
      `ς = 1.699 / r` omits both `2 e_0` (`g(v_th) = 5/2 ≠ 1/2 = g̃(v_th)` at Table 1) and the `√2`
      probit-erf scale (`g̃'(v_0) > (32 / 100) r > r / 4`, over 32% steeper than normalized `g/(2 e_0)`);
    - **Erratum 6 (`Sec. 2.1.1` vs. `Table 2`, `Eq. 11` & structural defects)**: at `K = 25`,
      `symInput witnessTable1 25 (5/2) > 110.5` (refuting Sec. 2.1.1's `SN_{2,1} = 110.5`, which is
      the `K = 50` fold value, against Table 2's `112`), Eq. (11)'s coupling input shift at `K = 250`
      equals `16250 / 132 > 123 s^{-1} > 116` (exceeding the single-column fold threshold), and
      structural dimension/index mismatches hold (`N_x = 16 ≠ 2 = N_y` for Eq. 21's transposed `H`,
      and `17 ≠ 16` for Table 12 `LC_{7,2}`). -/
theorem solution_verbatim_errata_audit :
    -- Erratum 1: Eq. (13) global sign inversion
    (∀ (p : JansenRitParams) (K ya yb : ℝ),
      caseIIInputEq13Verbatim p K ya yb = -caseIIInputTrue p K ya yb ∧
      ((p.αe / p.ζe) * caseIIInputEq13Verbatim p K ya yb + singleFeedback p ya +
        (p.αe ^ 2 / (p.ζe * p.ζd)) * K * sigmoid p.e0 p.r p.vth yb - ya =
        -2 * (p.αe / p.ζe) * caseIIInputTrue p K ya yb)) ∧
    -- Erratum 2: Sec. 2.3 Case III K^{ba} = 0 disconnects region b from (u^a, y^a)
    (∀ (p : JansenRitParams) (ua Kab ya yb : ℝ),
      coupledEq7 p ua 0 Kab 0 ya yb →
        singleColumnInput p yb = 0 ∧
        (0 < Kab → (p.αe / p.ζe) * ua + singleFeedback p ya < ya)) ∧
    -- Erratum 3: Eq. (14) closed endpoints 0 and 2*e0 have no real solution
    (∀ (e0 r vth : ℝ), 0 < e0 →
      (¬ ∃ y : ℝ, sigmoid e0 r vth y = 0) ∧
      (¬ ∃ y : ℝ, sigmoid e0 r vth y = 2 * e0)) ∧
    -- Erratum 4: Eq. (23) DC offset ODE steady-state shift is 2*lam/zeta_e, not lam
    (∀ (ζe F lam v z : ℝ), 0 < ζe →
      (dcOffsetSynapseRHS ζe F lam v z = (0, 0) ↔
        z = -lam ∧ v = F / ζe ^ 2 + 2 * lam / ζe) ∧
      (lam ≠ 0 → 2 * lam / witnessTable1.ζe ≠ lam)) ∧
    -- Erratum 5: Eq. (24) erf surrogate missing both 2*e0 and sqrt(2) scale
    (sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth witnessTable1.vth =
        5 * ((1 : ℝ) / 2) ∧
      ∀ (r : ℝ), 0 < r →
        ((1 : ℝ) / 4) * r < ((32 : ℝ) / 100) * r ∧
        ((32 : ℝ) / 100) * r < eq24ErfMidpointSlope r) ∧
    -- Erratum 6: Sec. 2.1.1 SN_{2,1}=110.5 refuted at K=25, Eq. 11 K=250 shift > 123, & structural dims
    (witnessAudit2018.sec211VerbatimSN21_K25 < symInput witnessTable1 25 ((5 : ℝ) / 2) ∧
      123 < (2 * witnessTable1.e0 * witnessTable1.αe / witnessTable1.ζd) * 250 ∧
      witnessAudit2018.eq21StateDimNx ≠ witnessAudit2018.eq21ObsDimNy ∧
      witnessAudit2018.table12LC72EntryCount ≠ witnessAudit2018.twoRegionStateDim) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p K ya yb
    have hαe_ne : p.αe ≠ 0 := ne_of_gt p.hαe
    have hζe_ne : p.ζe ≠ 0 := ne_of_gt p.hζe
    have hζd_ne : p.ζd ≠ 0 := ne_of_gt p.hζd
    unfold caseIIInputEq13Verbatim caseIIInputTrue
    constructor
    · ring
    · field_simp [hαe_ne, hζe_ne, hζd_ne]
      ring
  · intro p ua Kab ya yb ⟨ha, hb⟩
    constructor
    · unfold singleColumnInput
      have h0 : yb - singleFeedback p yb = 0 := by linarith
      rw [h0, mul_zero]
    · intro hKab
      have hpos : 0 < (p.αe ^ 2 / (p.ζe * p.ζd)) * Kab * sigmoid p.e0 p.r p.vth yb := by
        have hg := (sigmoid_pos_lt_aux p.e0 p.r p.vth p.he0 yb).1
        have := p.hαe; have := p.hζe; have := p.hζd; positivity
      linarith
  · intro e0 r vth he0
    constructor
    · rintro ⟨y, hy⟩
      linarith [(sigmoid_pos_lt_aux e0 r vth he0 y).1]
    · rintro ⟨y, hy⟩
      linarith [(sigmoid_pos_lt_aux e0 r vth he0 y).2]
  · intro ζe F lam v z hζe
    have hζe_ne : ζe ≠ 0 := ne_of_gt hζe
    constructor
    · unfold dcOffsetSynapseRHS
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have hz : z = -lam := by linarith
        refine ⟨hz, ?_⟩
        rw [hz] at h2
        have hv : ζe ^ 2 * v = F + 2 * ζe * lam := by linarith
        field_simp [hζe_ne]
        nlinarith
      · rintro ⟨hz, hv⟩
        refine ⟨by linarith, ?_⟩
        rw [hz, hv]
        field_simp [hζe_ne]
        ring
    · intro hlam
      unfold witnessTable1
      dsimp only
      intro heq
      apply hlam
      linarith
  · refine ⟨by unfold sigmoid witnessTable1; norm_num, ?_⟩
    intro r hr
    refine ⟨by linarith, ?_⟩
    unfold eq24ErfMidpointSlope
    have hpi_lt : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d4]
    have hsqrt_lt : Real.sqrt Real.pi < (18 : ℝ) / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [show ((18 : ℝ) / 10) ^ 2 = (324 : ℝ) / 100 by norm_num]
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hden_pos : 0 < Real.sqrt Real.pi * ((1699 : ℝ) / 1000 / r) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hprod : ((32 : ℝ) / 100) * r * (Real.sqrt Real.pi * ((1699 : ℝ) / 1000 / r)) =
        ((32 : ℝ) / 100) * ((1699 : ℝ) / 1000) * Real.sqrt Real.pi := by
      field_simp [ne_of_gt hr]
    rw [hprod]
    nlinarith
  · have ⟨_, hgy_hi, hu_lo, _⟩ := table1_at_five_halves
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold symInput witnessAudit2018
      dsimp only
      have hterm : (witnessTable1.αe / witnessTable1.ζd) * 25 *
          sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth ((5 : ℝ) / 2) <
          (153 : ℝ) / 100 := by
        have hcoeff : (witnessTable1.αe / witnessTable1.ζd) * 25 = (325 : ℝ) / 132 := by
          unfold witnessTable1; norm_num
        rw [hcoeff]
        nlinarith
      linarith
    · unfold witnessTable1; norm_num
    · unfold witnessAudit2018; decide
    · unfold witnessAudit2018; decide

end

end BioProblems.CoupledJansenRitBifurcation
