import BioProblems.Statements.NeuronIonHomeostasisBistability

/-!
# Formal Proofs for Bistable Dynamics Underlying Excitability of Ion Homeostasis in Neuron Models

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical errata (audited directly against `PMC4006707.pdf`
and `PMC4006707.xml`) for:

Niklas Hubel, Eckehard Scholl & Markus A. Dahlem (2014),
*Bistable Dynamics Underlying Excitability of Ion Homeostasis in Neuron Models*,
*PLoS Computational Biology* 10(5): e1003551,
DOI:10.1371/journal.pcbi.1003551, PMID:24784149, PMCID:PMC4006707.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.NeuronIonHomeostasisBistability

noncomputable section

/-! ### Auxiliary Exponential & Logarithm Numerical Bounds -/

private lemma exp_one_gt_2718 : (2718 : ℝ) / 1000 < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma exp_one_lt_2719 : Real.exp 1 < (2719 : ℝ) / 1000 := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma exp_pow_eq_exp_one_pow (x : ℝ) (n m : ℕ) (h : (n : ℝ) * x = (m : ℝ)) :
    (Real.exp x) ^ n = (Real.exp 1) ^ m := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, h]

private lemma pow_lt_pow_cancel {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (h : a ^ n < b ^ n) :
    a < b := by
  by_contra hle
  have hba : b ≤ a := le_of_not_gt hle
  have := pow_le_pow_left₀ hb hba n
  linarith

private lemma exp_29_20_lt_40_9 : Real.exp ((29 : ℝ) / 20) < (40 : ℝ) / 9 := by
  apply pow_lt_pow_cancel (n := 20) (by norm_num : (0 : ℝ) ≤ 40 / 9)
  rw [exp_pow_eq_exp_one_pow ((29 : ℝ) / 20) 20 29 (by norm_num)]
  have h1 : (Real.exp 1) ^ 29 < ((2719 : ℝ) / 1000) ^ 29 :=
    pow_lt_pow_left₀ exp_one_lt_2719 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h2 : ((2719 : ℝ) / 1000) ^ 29 < ((40 : ℝ) / 9) ^ 20 := by norm_num
  linarith

private lemma forty_nine_lt_exp_3_2 : (40 : ℝ) / 9 < Real.exp ((3 : ℝ) / 2) := by
  apply pow_lt_pow_cancel (n := 2) (le_of_lt (Real.exp_pos _))
  rw [exp_pow_eq_exp_one_pow ((3 : ℝ) / 2) 2 3 (by norm_num)]
  have h1 : ((2718 : ℝ) / 1000) ^ 3 < (Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ exp_one_gt_2718 (by norm_num) (by norm_num)
  have h2 : ((40 : ℝ) / 9) ^ 2 < ((2718 : ℝ) / 1000) ^ 3 := by norm_num
  linarith

private lemma exp_17_5_lt_Ki_Ke : Real.exp ((17 : ℝ) / 5) < (13099 : ℝ) / 400 := by
  apply pow_lt_pow_cancel (n := 5) (by norm_num : (0 : ℝ) ≤ 13099 / 400)
  rw [exp_pow_eq_exp_one_pow ((17 : ℝ) / 5) 5 17 (by norm_num)]
  have h1 : (Real.exp 1) ^ 17 < ((2719 : ℝ) / 1000) ^ 17 :=
    pow_lt_pow_left₀ exp_one_lt_2719 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h2 : ((2719 : ℝ) / 1000) ^ 17 < ((13099 : ℝ) / 400) ^ 5 := by norm_num
  linarith

private lemma Ki_Ke_lt_exp_7_2 : (13099 : ℝ) / 400 < Real.exp ((7 : ℝ) / 2) := by
  apply pow_lt_pow_cancel (n := 2) (le_of_lt (Real.exp_pos _))
  rw [exp_pow_eq_exp_one_pow ((7 : ℝ) / 2) 2 7 (by norm_num)]
  have h1 : ((2718 : ℝ) / 1000) ^ 7 < (Real.exp 1) ^ 7 :=
    pow_lt_pow_left₀ exp_one_gt_2718 (by norm_num) (by norm_num)
  have h2 : ((13099 : ℝ) / 400) ^ 2 < ((2718 : ℝ) / 1000) ^ 7 := by norm_num
  linarith

private lemma exp_5_2_lt_Cle_Cli : Real.exp ((5 : ℝ) / 2) < (12400 : ℝ) / 966 := by
  apply pow_lt_pow_cancel (n := 2) (by norm_num : (0 : ℝ) ≤ 12400 / 966)
  rw [exp_pow_eq_exp_one_pow ((5 : ℝ) / 2) 2 5 (by norm_num)]
  have h1 : (Real.exp 1) ^ 5 < ((2719 : ℝ) / 1000) ^ 5 :=
    pow_lt_pow_left₀ exp_one_lt_2719 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h2 : ((2719 : ℝ) / 1000) ^ 5 < ((12400 : ℝ) / 966) ^ 2 := by norm_num
  linarith

private lemma Cle_Cli_lt_exp_13_5 : (12400 : ℝ) / 966 < Real.exp ((13 : ℝ) / 5) := by
  apply pow_lt_pow_cancel (n := 5) (le_of_lt (Real.exp_pos _))
  rw [exp_pow_eq_exp_one_pow ((13 : ℝ) / 5) 5 13 (by norm_num)]
  have h1 : ((2718 : ℝ) / 1000) ^ 13 < (Real.exp 1) ^ 13 :=
    pow_lt_pow_left₀ exp_one_gt_2718 (by norm_num) (by norm_num)
  have h2 : ((12400 : ℝ) / 966) ^ 5 < ((2718 : ℝ) / 1000) ^ 13 := by norm_num
  linarith

private lemma twelve_lt_exp_5_2 : (12 : ℝ) < Real.exp ((5 : ℝ) / 2) := by
  apply pow_lt_pow_cancel (n := 2) (le_of_lt (Real.exp_pos _))
  rw [exp_pow_eq_exp_one_pow ((5 : ℝ) / 2) 2 5 (by norm_num)]
  have h1 : ((2718 : ℝ) / 1000) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ exp_one_gt_2718 (by norm_num) (by norm_num)
  have h2 : (12 : ℝ) ^ 2 < ((2718 : ℝ) / 1000) ^ 5 := by norm_num
  linarith

private lemma exp_13_5_lt_fourteen : Real.exp ((13 : ℝ) / 5) < (14 : ℝ) := by
  apply pow_lt_pow_cancel (n := 5) (by norm_num : (0 : ℝ) ≤ 14)
  rw [exp_pow_eq_exp_one_pow ((13 : ℝ) / 5) 5 13 (by norm_num)]
  have h1 : (Real.exp 1) ^ 13 < ((2719 : ℝ) / 1000) ^ 13 :=
    pow_lt_pow_left₀ exp_one_lt_2719 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have h2 : ((2719 : ℝ) / 1000) ^ 13 < (14 : ℝ) ^ 5 := by norm_num
  linarith

private lemma log_40_9_bounds :
    (29 : ℝ) / 20 < Real.log ((40 : ℝ) / 9) ∧ Real.log ((40 : ℝ) / 9) < (3 : ℝ) / 2 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact exp_29_20_lt_40_9
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact forty_nine_lt_exp_3_2

private lemma log_Ki_Ke_bounds :
    (17 : ℝ) / 5 < Real.log ((13099 : ℝ) / 400) ∧ Real.log ((13099 : ℝ) / 400) < (7 : ℝ) / 2 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact exp_17_5_lt_Ki_Ke
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact Ki_Ke_lt_exp_7_2

private lemma log_Cle_Cli_bounds :
    (5 : ℝ) / 2 < Real.log ((12400 : ℝ) / 966) ∧ Real.log ((12400 : ℝ) / 966) < (13 : ℝ) / 5 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact exp_5_2_lt_Cle_Cli
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact Cle_Cli_lt_exp_13_5

private lemma exp_68_div_VT_bounds :
    (12 : ℝ) < Real.exp (68 / paperVT) ∧ Real.exp (68 / paperVT) < (14 : ℝ) := by
  have hlo : (5 : ℝ) / 2 < 68 / paperVT := by unfold paperVT; norm_num
  have hhi : 68 / paperVT < (13 : ℝ) / 5 := by unfold paperVT; norm_num
  constructor
  · exact lt_trans twelve_lt_exp_5_2 (Real.exp_lt_exp.mpr hlo)
  · exact lt_trans (Real.exp_lt_exp.mpr hhi) exp_13_5_lt_fourteen

private lemma table1_ENa_bounds :
    (38 : ℝ) < nernstPotential paperVT 1 witnessTable1Conc.Na_e0 witnessTable1Conc.Na_i0 ∧
    nernstPotential paperVT 1 witnessTable1Conc.Na_e0 witnessTable1Conc.Na_i0 < (40 : ℝ) := by
  unfold nernstPotential witnessTable1Conc paperVT
  have hfrac : (120 : ℝ) / 27 = (40 : ℝ) / 9 := by norm_num
  rw [div_one, hfrac]
  have ⟨hlo, hhi⟩ := log_40_9_bounds
  constructor <;> nlinarith

private lemma table1_EK_bounds :
    -(94 : ℝ) < nernstPotential paperVT 1 witnessTable1Conc.K_e0 witnessTable1Conc.K_i0 ∧
    nernstPotential paperVT 1 witnessTable1Conc.K_e0 witnessTable1Conc.K_i0 < -(90 : ℝ) := by
  unfold nernstPotential witnessTable1Conc paperVT
  have hinv : (4 : ℝ) / ((13099 : ℝ) / 100) = ((13099 : ℝ) / 400)⁻¹ := by norm_num
  rw [div_one, hinv, Real.log_inv]
  have ⟨hlo, hhi⟩ := log_Ki_Ke_bounds
  constructor <;> nlinarith

private lemma table1_ECl_bounds :
    -(70 : ℝ) < nernstPotential paperVT (-1) witnessTable1Conc.Cl_e0 witnessTable1Conc.Cl_i0 ∧
    nernstPotential paperVT (-1) witnessTable1Conc.Cl_e0 witnessTable1Conc.Cl_i0 < -(66 : ℝ) := by
  unfold nernstPotential witnessTable1Conc paperVT
  have hfrac : (124 : ℝ) / ((966 : ℝ) / 100) = (12400 : ℝ) / 966 := by norm_num
  rw [hfrac]
  have ⟨hlo, hhi⟩ := log_Cle_Cli_bounds
  constructor <;> nlinarith

/-! ### Auxiliary Analytical Helpers for Suites 2, 3, 4, 6 -/

private lemma nernstPotential_swap (VT z c_e c_i : ℝ) (he : 0 < c_e) (hi : 0 < c_i) :
    nernstPotential VT z c_i c_e = -nernstPotential VT z c_e c_i := by
  unfold nernstPotential
  have h1 : c_i / c_e = (c_e / c_i)⁻¹ := by
    field_simp [ne_of_gt he, ne_of_gt hi]
  rw [h1, Real.log_inv]
  ring

private lemma hasDerivAt_nernst_massConserved (VT z α c_i0 c_e0 c_i : ℝ)
    (hi : 0 < c_i) (he : 0 < c_e0 + α * (c_i0 - c_i)) :
    HasDerivAt
      (fun x : ℝ => nernstPotential VT z (c_e0 + α * (c_i0 - x)) x)
      (-(VT / z) * (α * c_i0 + c_e0) / (c_i * (c_e0 + α * (c_i0 - c_i)))) c_i := by
  unfold nernstPotential
  have hnum : HasDerivAt (fun x : ℝ => c_e0 + α * (c_i0 - x)) (-α) c_i := by
    have hsub : HasDerivAt (fun x : ℝ => c_i0 - x) (0 - 1) c_i :=
      (hasDerivAt_const c_i c_i0).sub (hasDerivAt_id c_i)
    have hmul := hsub.const_mul α
    have hadd := (hasDerivAt_const c_i c_e0).add hmul
    refine hadd.congr_deriv ?_
    ring
  have hdiv :
      HasDerivAt (fun x : ℝ => (c_e0 + α * (c_i0 - x)) / x)
        ((-α * c_i - (c_e0 + α * (c_i0 - c_i)) * 1) / c_i ^ 2) c_i :=
    hnum.div (hasDerivAt_id c_i) (ne_of_gt hi)
  have hq_ne : (c_e0 + α * (c_i0 - c_i)) / c_i ≠ 0 :=
    ne_of_gt (div_pos he hi)
  have hlog := (hdiv.log hq_ne).const_mul (VT / z)
  refine hlog.congr_deriv ?_
  have hi_ne : c_i ≠ 0 := ne_of_gt hi
  have he_ne : c_e0 + α * (c_i0 - c_i) ≠ 0 := ne_of_gt he
  field_simp [hi_ne, he_ne]
  ring

private lemma hasDerivAt_pumpA_Nai (ρ Na_i K_e : ℝ) :
    HasDerivAt (fun x : ℝ => pumpA ρ x K_e) (pumpADerivNai ρ Na_i K_e) Na_i := by
  unfold pumpA pumpAFactor pumpADerivNai
  have hlin : HasDerivAt (fun x : ℝ => (25 - x) / 3) (-(1 : ℝ) / 3) Na_i := by
    have h1 : HasDerivAt (fun x : ℝ => 25 - x) (0 - 1) Na_i :=
      (hasDerivAt_const Na_i (25 : ℝ)).sub (hasDerivAt_id Na_i)
    have h2 := h1.div_const (3 : ℝ)
    refine h2.congr_deriv ?_
    ring
  have hden :
      HasDerivAt (fun x : ℝ => 1 + Real.exp ((25 - x) / 3))
        (0 + Real.exp ((25 - Na_i) / 3) * (-(1 : ℝ) / 3)) Na_i :=
    (hasDerivAt_const Na_i (1 : ℝ)).add hlin.exp
  have hden_ne : 1 + Real.exp ((25 - Na_i) / 3) ≠ 0 := by
    linarith [Real.exp_pos ((25 - Na_i) / 3)]
  have hinv := hden.inv hden_ne
  have hmul := (hinv.mul_const (1 + Real.exp ((11 : ℝ) / 2 - K_e))⁻¹).const_mul ρ
  refine hmul.congr_deriv ?_
  have hdenK_ne : 1 + Real.exp ((11 : ℝ) / 2 - K_e) ≠ 0 := by
    linarith [Real.exp_pos ((11 : ℝ) / 2 - K_e)]
  field_simp [hden_ne, hdenK_ne]
  ring

private lemma hasDerivAt_pumpA_Ke (ρ Na_i K_e : ℝ) :
    HasDerivAt (fun y : ℝ => pumpA ρ Na_i y) (pumpADerivKe ρ Na_i K_e) K_e := by
  unfold pumpA pumpAFactor pumpADerivKe
  have hlin : HasDerivAt (fun y : ℝ => (11 : ℝ) / 2 - y) (-1) K_e := by
    have h1 := (hasDerivAt_const K_e ((11 : ℝ) / 2)).sub (hasDerivAt_id K_e)
    refine h1.congr_deriv ?_
    ring
  have hden :
      HasDerivAt (fun y : ℝ => 1 + Real.exp ((11 : ℝ) / 2 - y))
        (0 + Real.exp ((11 : ℝ) / 2 - K_e) * (-1)) K_e :=
    (hasDerivAt_const K_e (1 : ℝ)).add hlin.exp
  have hden_ne : 1 + Real.exp ((11 : ℝ) / 2 - K_e) ≠ 0 := by
    linarith [Real.exp_pos ((11 : ℝ) / 2 - K_e)]
  have hinv := hden.inv hden_ne
  have hmul := (hinv.const_mul (1 + Real.exp ((25 - Na_i) / 3))⁻¹).const_mul ρ
  refine hmul.congr_deriv ?_
  have hdenNa_ne : 1 + Real.exp ((25 - Na_i) / 3) ≠ 0 := by
    linarith [Real.exp_pos ((25 - Na_i) / 3)]
  field_simp [hden_ne, hdenNa_ne]
  ring

private lemma donnanBalanceWithCl_strictAnti (Q_0 : ℝ) {M_cat M_Cl α r1 r2 : ℝ}
    (hMc : 0 < M_cat) (hMCl : 0 < M_Cl) (hα : 0 < α)
    (hr1 : 0 < r1) (hlt : r1 < r2) :
    donnanBalanceWithCl M_cat M_Cl α Q_0 r2 < donnanBalanceWithCl M_cat M_Cl α Q_0 r1 := by
  unfold donnanBalanceWithCl
  have hr2 : 0 < r2 := lt_trans hr1 hlt
  have hden1 : 0 < α + r1 := by linarith
  have hden2 : 0 < α + r2 := by linarith
  have hterm1 : M_cat / (α + r2) < M_cat / (α + r1) :=
    div_lt_div_of_pos_left hMc hden1 (by linarith)
  have hcl1 : 0 < α * r1 + 1 := by positivity
  have hcl2 : 0 < α * r2 + 1 := by positivity
  have hterm2 : r1 * M_Cl / (α * r1 + 1) < r2 * M_Cl / (α * r2 + 1) := by
    rw [div_lt_div_iff₀ hcl1 hcl2]
    have hdiff : r2 * M_Cl * (α * r1 + 1) - r1 * M_Cl * (α * r2 + 1) = M_Cl * (r2 - r1) := by ring
    have hpos : 0 < M_Cl * (r2 - r1) := mul_pos hMCl (sub_pos.mpr hlt)
    linarith
  linarith

private lemma donnanBalance_eq_zero_iff_quad {M_cat M_Cl α Q_0 r : ℝ}
    (hα : 0 < α) (hr : 0 < r) :
    donnanBalanceWithCl M_cat M_Cl α Q_0 r = 0 ↔ donnanQuadWithCl M_cat M_Cl α Q_0 r = 0 := by
  unfold donnanBalanceWithCl donnanQuadWithCl
  have hd1 : α + r ≠ 0 := ne_of_gt (by linarith)
  have hd2 : α * r + 1 ≠ 0 := ne_of_gt (by positivity)
  have hrel :
      (M_cat / (α + r) - r * M_Cl / (α * r + 1) - Q_0) * ((α + r) * (α * r + 1)) =
        -((α * Q_0 + M_Cl) * r ^ 2 +
          ((α ^ 2 + 1) * Q_0 + α * M_Cl - α * M_cat) * r +
          (α * Q_0 - M_cat)) := by
    field_simp [hd1, hd2]
    ring
  have hprod_ne : (α + r) * (α * r + 1) ≠ 0 := mul_ne_zero hd1 hd2
  constructor
  · intro h
    rw [h, zero_mul] at hrel
    linarith
  · intro h
    rw [h, neg_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right hprod_ne

private lemma donnanRatioWithCl_spec {M_cat M_Cl α Q_0 : ℝ}
    (_hMc : 0 < M_cat) (hMCl : 0 < M_Cl) (hα : 0 < α) (hQ0 : 0 < Q_0)
    (hgap : α * Q_0 < M_cat) :
    0 < donnanRatioWithCl M_cat M_Cl α Q_0 ∧
    donnanBalanceWithCl M_cat M_Cl α Q_0 (donnanRatioWithCl M_cat M_Cl α Q_0) = 0 := by
  set a := α * Q_0 + M_Cl
  set b := (α ^ 2 + 1) * Q_0 + α * M_Cl - α * M_cat
  set c := α * Q_0 - M_cat
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have ha : 0 < a := by positivity
  have hc : c < 0 := sub_neg.mpr hgap
  have hdisc : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hdisc_pos : 0 < b ^ 2 - 4 * a * c := lt_of_le_of_lt (sq_nonneg b) hdisc
  have hsqrt_gt : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hdisc
  have hnum_pos : 0 < -b + s := by
    have : b ≤ |b| := le_abs_self b
    linarith
  have hr_pos : 0 < donnanRatioWithCl M_cat M_Cl α Q_0 := by
    change 0 < (-b + s) / (2 * a)
    exact div_pos hnum_pos (by linarith)
  refine ⟨hr_pos, ?_⟩
  rw [donnanBalance_eq_zero_iff_quad hα hr_pos]
  unfold donnanQuadWithCl
  change a * (((-b + s) / (2 * a)) ^ 2) + b * ((-b + s) / (2 * a)) + c = 0
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hsq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (le_of_lt hdisc_pos)
  field_simp [ha_ne]
  nlinarith [hsq]

/-! ### Suite 1: Mass Conservation, Capacitive Electroneutrality, Non-Hyperbolicity & Verbatim Erratum 2 -/

/-- **Theorem 1 (Mass & Capacitive Electroneutrality Conservation, Structural Non-Hyperbolicity &
    Verbatim Erratum 2; Eqs. 1, 17-29, pp. 3-6)**:
    For the minimal ion-based neuron model (Eqs. 17-29):
    1. Exact 3:2 Na+/K+-ATPase charge stoichiometry:
       `(I_Na + 3 I_p) + (I_K - 2 I_p) + I_Cl = I_Na + I_K + I_Cl + I_p`.
    2. Exact capacitive charge conservation (Eq. 28) for `I_app = 0`:
       `C_m * dV/dt = (omega_i / gamma) * (dNa_i/dt + dK_i/dt - dCl_i/dt)` identically for all
       current laws (Nernst or GHK).
    3. Exact equivalence between preserving `chargeInvariant`, Eq. (27) (`Delta Q_i = kappa Delta V`),
       and Eq. (29) (`Na_i = reducedNai ...`).
    4. Exact total ion mass conservation `omega_i c_i + omega_e c_e = omega_i c_i0 + omega_e c_e0`
       (Eqs. 22, 24-26), plus exact volume-fraction / volume-ratio identity
       `volumeRatio = (1 - f) / f`.
    5. Structural non-hyperbolicity (p. 6): any equilibrium of the full unreduced 4-equation system
       requires `I_app = 0`; equivalently, no steady state exists for any constant `I_app != 0`.
    6. Exact 3:2 steady-state balance `I_Na = -3 I_p`, `I_K = 2 I_p`, `I_Cl = 0`, and
       `2 I_Na + 3 I_K = 0`.
    7. **Verbatim Erratum 2 (p. 3)**: at any 3:2 pumped resting state (`I_Na + 3 I_p = 0`,
       `I_K - 2 I_p = 0`, `I_Cl = 0`, `I_p > 0`), the unpumped HH current sum equals `-I_p < 0`,
       forcing `dV/dt = I_p / C_m > 0 != 0` in Eq. (1); concretely on Table 1's leak conductances
       and Nernst potentials at `V = -68 mV`, `I_Na^l + I_K^l + I_Cl^l = -12769 / 20000 < 0`
       (`-0.63845 uA/cm^2`), refuting p. 3's claim that Eq. (1) has an equilibrium at `V = -68 mV`. -/
theorem solution_mass_charge_conservation_and_erratum2 :
    (∀ I_Na I_K I_Cl I_p : ℝ,
      (I_Na + 3 * I_p) + (I_K - 2 * I_p) + I_Cl = I_Na + I_K + I_Cl + I_p) ∧
    (∀ (p : IonModelParams) (I_Na I_K I_Cl I_p : ℝ),
      p.Cm * dVDtIon p I_Na I_K I_Cl I_p 0 =
        (p.omega_i / p.gamma_eff) * (dNaiDt p I_Na I_p + dKiDt p I_K I_p - dCliDt p I_Cl)) ∧
    (∀ (p : IonModelParams) (V0 Na_i0 K_i0 Cl_i0 V Na_i K_i Cl_i : ℝ),
      (chargeInvariant p V Na_i K_i Cl_i = chargeInvariant p V0 Na_i0 K_i0 Cl_i0 ↔
        (Na_i - Na_i0) + (K_i - K_i0) - (Cl_i - Cl_i0) = capCoupling p * (V - V0)) ∧
      (chargeInvariant p V Na_i K_i Cl_i = chargeInvariant p V0 Na_i0 K_i0 Cl_i0 ↔
        Na_i = reducedNai p Na_i0 K_i0 Cl_i0 V0 K_i Cl_i V)) ∧
    (∀ (ω_i ω_e c_i0 c_e0 c_i : ℝ), 0 < ω_i → 0 < ω_e →
      totalIonAmount ω_i ω_e c_i (ecsConc ω_i ω_e c_i0 c_e0 c_i) =
        totalIonAmount ω_i ω_e c_i0 c_e0 ∧
      0 < ecsVolumeFraction ω_i ω_e ∧
      ecsVolumeFraction ω_i ω_e < 1 ∧
      volumeRatio ω_i ω_e = (1 - ecsVolumeFraction ω_i ω_e) / ecsVolumeFraction ω_i ω_e) ∧
    (∀ (p : IonModelParams) (I_Na I_K I_Cl I_p I_app : ℝ),
      dNaiDt p I_Na I_p = 0 → dKiDt p I_K I_p = 0 → dCliDt p I_Cl = 0 →
      dVDtIon p I_Na I_K I_Cl I_p I_app = 0 → I_app = 0) ∧
    (∀ (p : IonModelParams) (I_Na I_K I_Cl I_p : ℝ),
      dNaiDt p I_Na I_p = 0 → dKiDt p I_K I_p = 0 → dCliDt p I_Cl = 0 →
      I_Na = -3 * I_p ∧ I_K = 2 * I_p ∧ I_Cl = 0 ∧ 2 * I_Na + 3 * I_K = 0) ∧
    ((∀ (p : IonModelParams) (I_Na I_K I_Cl I_p : ℝ),
      dNaiDt p I_Na I_p = 0 → dKiDt p I_K I_p = 0 → dCliDt p I_Cl = 0 → 0 < I_p →
      I_Na + I_K + I_Cl = -I_p ∧
      I_Na + I_K + I_Cl < 0 ∧
      dVDtHH p.Cm I_Na I_K I_Cl 0 = I_p / p.Cm ∧
      0 < dVDtHH p.Cm I_Na I_K I_Cl 0) ∧
      nernstCurrent paperGNaL (-68) paperENaTable1 +
        nernstCurrent paperGKL (-68) paperEKTable1 +
        nernstCurrent paperGClL (-68) paperEClTable1 = -(12769 : ℝ) / 20000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I_Na I_K I_Cl I_p; ring
  · intro p I_Na I_K I_Cl I_p
    unfold dVDtIon dNaiDt dKiDt dCliDt
    have hCm := ne_of_gt p.Cm_pos
    have hwi := ne_of_gt p.omega_i_pos
    have hg := ne_of_gt p.gamma_pos
    field_simp [hCm, hwi, hg]
    ring
  · intro p V0 Na_i0 K_i0 Cl_i0 V Na_i K_i Cl_i
    unfold chargeInvariant capCoupling reducedNai
    have hCm := ne_of_gt p.Cm_pos
    have hwi := ne_of_gt p.omega_i_pos
    have hg := ne_of_gt p.gamma_pos
    have h1 :
        V - p.omega_i / (p.Cm * p.gamma_eff) * (Na_i + K_i - Cl_i) =
          V0 - p.omega_i / (p.Cm * p.gamma_eff) * (Na_i0 + K_i0 - Cl_i0) ↔
        (Na_i - Na_i0) + (K_i - K_i0) - (Cl_i - Cl_i0) = p.Cm * p.gamma_eff / p.omega_i * (V - V0) := by
      constructor
      · intro h
        have hmul := congrArg (fun x : ℝ => x * (p.Cm * p.gamma_eff / p.omega_i)) h
        field_simp [hCm, hwi, hg] at hmul ⊢
        linarith
      · intro h
        have hmul := congrArg (fun x : ℝ => x * (p.omega_i / (p.Cm * p.gamma_eff))) h
        field_simp [hCm, hwi, hg] at hmul ⊢
        linarith
    refine ⟨h1, ?_⟩
    rw [h1]
    unfold capCoupling
    constructor <;> intro h <;> linarith
  · intro ω_i ω_e c_i0 c_e0 c_i hwi hwe
    unfold totalIonAmount ecsConc ecsVolumeFraction volumeRatio
    have hwe_ne := ne_of_gt hwe
    have hsum_pos : 0 < ω_i + ω_e := by linarith
    have hsum_ne := ne_of_gt hsum_pos
    refine ⟨?_, div_pos hwe hsum_pos, (div_lt_one hsum_pos).mpr (by linarith), ?_⟩
    · field_simp [hwe_ne]; ring
    · field_simp [hwe_ne, hsum_ne]; ring
  · intro p I_Na I_K I_Cl I_p I_app hNa hK hCl hV
    simp only [dNaiDt, dKiDt, dCliDt, dVDtIon] at hNa hK hCl hV
    have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
    have hCm_ne : (1 : ℝ) / p.Cm ≠ 0 := ne_of_gt (div_pos one_pos p.Cm_pos)
    have h1 : I_Na + 3 * I_p = 0 := by
      rcases mul_eq_zero.mp hNa with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h2 : I_K - 2 * I_p = 0 := by
      rcases mul_eq_zero.mp hK with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h3 : I_Cl = 0 := (mul_eq_zero.mp hCl).resolve_left hcoeff
    have h4 : I_Na + I_K + I_Cl + I_p - I_app = 0 := by
      rcases mul_eq_zero.mp hV with h | h
      · exact absurd (neg_eq_zero.mp h) hCm_ne
      · exact h
    linarith
  · intro p I_Na I_K I_Cl I_p hNa hK hCl
    simp only [dNaiDt, dKiDt, dCliDt] at hNa hK hCl
    have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
    have h1 : I_Na + 3 * I_p = 0 := by
      rcases mul_eq_zero.mp hNa with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h2 : I_K - 2 * I_p = 0 := by
      rcases mul_eq_zero.mp hK with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h3 : I_Cl = 0 := (mul_eq_zero.mp hCl).resolve_left hcoeff
    exact ⟨by linarith, by linarith, h3, by linarith⟩
  · constructor
    · intro p I_Na I_K I_Cl I_p hNa hK hCl hIp
      simp only [dNaiDt, dKiDt, dCliDt] at hNa hK hCl
      have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
      have h1 : I_Na + 3 * I_p = 0 := by
        rcases mul_eq_zero.mp hNa with h | h
        · exact absurd (neg_eq_zero.mp h) hcoeff
        · exact h
      have h2 : I_K - 2 * I_p = 0 := by
        rcases mul_eq_zero.mp hK with h | h
        · exact absurd (neg_eq_zero.mp h) hcoeff
        · exact h
      have h3 : I_Cl = 0 := (mul_eq_zero.mp hCl).resolve_left hcoeff
      have hsum : I_Na + I_K + I_Cl = -I_p := by linarith
      unfold dVDtHH
      have hdV : -(1 / p.Cm) * (I_Na + I_K + I_Cl - 0) = I_p / p.Cm := by
        rw [hsum]; ring
      exact ⟨hsum, by linarith, hdV, by rw [hdV]; exact div_pos hIp p.Cm_pos⟩
    · unfold nernstCurrent paperGNaL paperGKL paperGClL paperENaTable1 paperEKTable1 paperEClTable1
      norm_num

/-! ### Suite 2: Nernst Potential Identities, Monotonicity, Chloride Inversion & Verbatim Erratum 1 -/

/-- **Theorem 2 (Nernst Potential Theory, Global Chloride Inversion & Verbatim Erratum 1;
    Eq. 14, Table 1, pp. 3, 12-13)**:
    1. Exact concentration-swap antisymmetry `E(z, c_i, c_e) = -E(z, c_e, c_i)`.
    2. Exact uniform scale invariance `E(z, chi * c_e, chi * c_i) = E(z, c_e, c_i)` for `chi > 0`.
    3. Exact sign characterization for cations (`z = +1`: `E > 0 <-> c_e > c_i`,
       `E = 0 <-> c_e = c_i`, `E < 0 <-> c_e < c_i`) and chloride (`z = -1`: reversed signs).
    4. Exact `HasDerivAt` derivative along the mass-conserved manifold `c_e(c_i) = c_e0 + alpha (c_i0 - c_i)`:
       strictly negative for cations (`z = +1`) and strictly positive for chloride (`z = -1`).
    5. Exact global chloride equilibrium inversion: for every `V in R`, `VT, alpha, M_Cl > 0`,
       `Cl_i*(V) > 0`, `Cl_e*(V) > 0`, `alpha * Cl_i*(V) + Cl_e*(V) = M_Cl`, and
       `E_Cl(Cl_e*(V), Cl_i*(V)) = V`.
    6. Certified Table 1 Nernst bounds (`E_Na in (38, 40)`, `E_K in (-94, -90)`, `E_Cl in (-70, -66)` mV)
       and **Verbatim Erratum 1**: following Table 1's inverted `ECS`/`ICS` descriptions swaps
       `(c_e, c_i)` and flips the sign of every Nernst potential (`E_Na_swap < -38 < 0`,
       `E_K_swap > 90 > 0`, `E_Cl_swap > 66 > 0`). -/
theorem solution_nernst_potentials_and_erratum1 :
    (∀ VT z c_e c_i : ℝ, 0 < c_e → 0 < c_i →
      nernstPotential VT z c_i c_e = -nernstPotential VT z c_e c_i) ∧
    (∀ VT z χ c_e c_i : ℝ, 0 < χ →
      nernstPotential VT z (χ * c_e) (χ * c_i) = nernstPotential VT z c_e c_i) ∧
    (∀ VT c_e c_i : ℝ, 0 < VT → 0 < c_e → 0 < c_i →
      (0 < nernstPotential VT 1 c_e c_i ↔ c_i < c_e) ∧
      (nernstPotential VT 1 c_e c_i = 0 ↔ c_e = c_i) ∧
      (nernstPotential VT 1 c_e c_i < 0 ↔ c_e < c_i) ∧
      (nernstPotential VT (-1) c_e c_i < 0 ↔ c_i < c_e) ∧
      (nernstPotential VT (-1) c_e c_i = 0 ↔ c_e = c_i) ∧
      (0 < nernstPotential VT (-1) c_e c_i ↔ c_e < c_i)) ∧
    (∀ VT α c_i0 c_e0 c_i : ℝ, 0 < VT → 0 < α → 0 < c_i →
      0 < c_e0 + α * (c_i0 - c_i) → 0 < α * c_i0 + c_e0 →
      HasDerivAt
        (fun x : ℝ => nernstPotential VT 1 (c_e0 + α * (c_i0 - x)) x)
        (-(VT * (α * c_i0 + c_e0)) / (c_i * (c_e0 + α * (c_i0 - c_i)))) c_i ∧
      -(VT * (α * c_i0 + c_e0)) / (c_i * (c_e0 + α * (c_i0 - c_i))) < 0 ∧
      HasDerivAt
        (fun x : ℝ => nernstPotential VT (-1) (c_e0 + α * (c_i0 - x)) x)
        (VT * (α * c_i0 + c_e0) / (c_i * (c_e0 + α * (c_i0 - c_i)))) c_i ∧
      0 < VT * (α * c_i0 + c_e0) / (c_i * (c_e0 + α * (c_i0 - c_i)))) ∧
    (∀ VT α M_Cl V : ℝ, 0 < VT → 0 < α → 0 < M_Cl →
      0 < clEquilICS VT α M_Cl V ∧
      0 < clEquilECS VT α M_Cl V ∧
      α * clEquilICS VT α M_Cl V + clEquilECS VT α M_Cl V = M_Cl ∧
      nernstPotential VT (-1) (clEquilECS VT α M_Cl V) (clEquilICS VT α M_Cl V) = V) ∧
    ((38 : ℝ) < nernstPotential paperVT 1 witnessTable1Conc.Na_e0 witnessTable1Conc.Na_i0 ∧
      nernstPotential paperVT 1 witnessTable1Conc.Na_e0 witnessTable1Conc.Na_i0 < 40 ∧
      -(94 : ℝ) < nernstPotential paperVT 1 witnessTable1Conc.K_e0 witnessTable1Conc.K_i0 ∧
      nernstPotential paperVT 1 witnessTable1Conc.K_e0 witnessTable1Conc.K_i0 < -90 ∧
      -(70 : ℝ) < nernstPotential paperVT (-1) witnessTable1Conc.Cl_e0 witnessTable1Conc.Cl_i0 ∧
      nernstPotential paperVT (-1) witnessTable1Conc.Cl_e0 witnessTable1Conc.Cl_i0 < -66 ∧
      nernstPotential paperVT 1 witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0 < -38 ∧
      (90 : ℝ) < nernstPotential paperVT 1 witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 ∧
      (66 : ℝ) < nernstPotential paperVT (-1) witnessTable1Conc.Cl_i0 witnessTable1Conc.Cl_e0) := by
  refine ⟨nernstPotential_swap, ?_, ?_, ?_, ?_, ?_⟩
  · intro VT z χ c_e c_i hχ
    unfold nernstPotential
    rw [mul_div_mul_left _ _ (ne_of_gt hχ)]
  · intro VT c_e c_i hVT he hi
    have hq_pos : 0 < c_e / c_i := div_pos he hi
    have hlog_pos : 0 < Real.log (c_e / c_i) ↔ c_i < c_e := by
      rw [Real.log_pos_iff (le_of_lt hq_pos), one_lt_div hi]
    have hlog_zero : Real.log (c_e / c_i) = 0 ↔ c_e = c_i := by
      rw [Real.log_eq_zero]
      have hne0 : c_e / c_i ≠ 0 := ne_of_gt hq_pos
      have hne_neg1 : c_e / c_i ≠ -1 := by linarith
      simp [hne0, hne_neg1, div_eq_one_iff_eq (ne_of_gt hi)]
    have hlog_neg : Real.log (c_e / c_i) < 0 ↔ c_e < c_i := by
      rw [Real.log_neg_iff hq_pos, div_lt_one hi]
    have hdiv_neg1 : VT / (-1 : ℝ) = -VT := by ring
    unfold nernstPotential
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_one, mul_pos_iff_of_pos_left hVT, hlog_pos]
    · rw [div_one, mul_eq_zero, or_iff_right (ne_of_gt hVT), hlog_zero]
    · rw [div_one, ← hlog_neg]
      constructor <;> intro h <;> nlinarith
    · rw [hdiv_neg1, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hVT, hlog_pos]
    · rw [hdiv_neg1, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right (ne_of_gt hVT), hlog_zero]
    · rw [hdiv_neg1, neg_mul, neg_pos, ← hlog_neg]
      constructor <;> intro h <;> nlinarith
  · intro VT α c_i0 c_e0 c_i hVT hα hi he hM
    have hd1 := hasDerivAt_nernst_massConserved VT 1 α c_i0 c_e0 c_i hi he
    have hd2 := hasDerivAt_nernst_massConserved VT (-1) α c_i0 c_e0 c_i hi he
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine hd1.congr_deriv ?_; ring
    · have hnum : 0 < VT * (α * c_i0 + c_e0) := mul_pos hVT hM
      have hden : 0 < c_i * (c_e0 + α * (c_i0 - c_i)) := mul_pos hi he
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden
    · refine hd2.congr_deriv ?_; ring
    · exact div_pos (mul_pos hVT hM) (mul_pos hi he)
  · intro VT α M_Cl V hVT hα hM
    unfold clEquilICS clEquilECS nernstPotential
    have hexp : 0 < Real.exp (V / VT) := Real.exp_pos _
    have hden : 0 < α * Real.exp (V / VT) + 1 := by positivity
    have hden_ne : α * Real.exp (V / VT) + 1 ≠ 0 := ne_of_gt hden
    refine ⟨div_pos (mul_pos hM hexp) hden, div_pos hM hden, ?_, ?_⟩
    · field_simp [hden_ne]
    · have hratio :
          M_Cl / (α * Real.exp (V / VT) + 1) /
            (M_Cl * Real.exp (V / VT) / (α * Real.exp (V / VT) + 1)) =
            Real.exp (-(V / VT)) := by
        rw [Real.exp_neg]
        have hM_ne := ne_of_gt hM
        have he_ne := ne_of_gt hexp
        field_simp [hden_ne, hM_ne, he_ne]
      rw [hratio, Real.log_exp]
      have hVT_ne := ne_of_gt hVT
      field_simp [hVT_ne]
  · have ⟨hNaLo, hNaHi⟩ := table1_ENa_bounds
    have ⟨hKLo, hKHi⟩ := table1_EK_bounds
    have ⟨hClLo, hClHi⟩ := table1_ECl_bounds
    have hNaSwap := nernstPotential_swap paperVT 1 witnessTable1Conc.Na_e0 witnessTable1Conc.Na_i0
      witnessTable1Conc.Na_e0_pos witnessTable1Conc.Na_i0_pos
    have hKSwap := nernstPotential_swap paperVT 1 witnessTable1Conc.K_e0 witnessTable1Conc.K_i0
      witnessTable1Conc.K_e0_pos witnessTable1Conc.K_i0_pos
    have hClSwap := nernstPotential_swap paperVT (-1) witnessTable1Conc.Cl_e0 witnessTable1Conc.Cl_i0
      witnessTable1Conc.Cl_e0_pos witnessTable1Conc.Cl_i0_pos
    refine ⟨hNaLo, hNaHi, hKLo, hKHi, hClLo, hClHi, ?_, ?_, ?_⟩ <;> linarith

/-! ### Suite 3: 3:2 Na+/K+-ATPase Pump Models A & B, Sigmoidal Fit `h_sig` & `chi_A` Symmetry -/

/-- **Theorem 3 (3:2 Na+/K+-ATPase Pump Models A & B, Sigmoidal Gating Reduction & `chi_A`
    Membrane-Surface Rescaling Symmetry; Eqs. 16, 21, 34; pp. 3-4, 9, 12-13)**:
    1. Pump Model A (Eq. 21): for `rho > 0`, `0 < pumpA rho Na_i K_e < rho`; exact `HasDerivAt`
       partial derivatives `pumpADerivNai > 0` and `pumpADerivKe > 0`; strict monotonicity in
       `Na_i`, `K_e`, and `rho`; and exact exponential FES saturation gap bound
       `rho - pumpA rho Na_i K_e <= rho * (exp((25 - Na_i)/3) + exp(5.5 - K_e))`.
    2. Pump Model B (Eq. 34): for `rhoB, Na_i, K_e > 0`, `0 < pumpB rhoB Na_i K_e < rhoB`; strict
       monotonicity in `Na_i`, `K_e`, and `rhoB`; and exact characteristic value
       `pumpB rhoB 10 3.5 = rhoB / 32`.
    3. Sigmoidal inactivation reduction `h_sig(n)` (Eq. 16): algebraic identity
       `h_sig(n) = 1 / (1 + exp(6.5 * (n - 0.35)))`, strict global bounds `0 < h_sig(n) < 1`,
       midpoint `h_sig(0.35) = 1/2`, central symmetry `h_sig(0.35 + delta) + h_sig(0.35 - delta) = 1`,
       and strict monotone decrease in `n`.
    4. Exact `chi_A` membrane-surface rescaling symmetry (pp. 12-13): under `gamma -> chi_A * gamma`
       and rescaled concentrations `c_tilde = c / chi_A` (`chi_A > 0`), the ion rate equations
       (17)-(19), mass conservation (24)-(26), and sodium charge constraint (29) are identically
       invariant (isolating `chi_A` solely inside the saturated pump arguments). -/
theorem solution_pump_models_gating_and_surface_symmetry :
    (∀ ρ Na_i K_e : ℝ, 0 < ρ →
      0 < pumpA ρ Na_i K_e ∧
      pumpA ρ Na_i K_e < ρ ∧
      HasDerivAt (fun x : ℝ => pumpA ρ x K_e) (pumpADerivNai ρ Na_i K_e) Na_i ∧
      0 < pumpADerivNai ρ Na_i K_e ∧
      HasDerivAt (fun y : ℝ => pumpA ρ Na_i y) (pumpADerivKe ρ Na_i K_e) K_e ∧
      0 < pumpADerivKe ρ Na_i K_e ∧
      ρ - pumpA ρ Na_i K_e ≤ ρ * (Real.exp ((25 - Na_i) / 3) + Real.exp ((11 : ℝ) / 2 - K_e))) ∧
    (∀ ρ Na1 Na2 K1 K2 : ℝ, 0 < ρ → Na1 < Na2 → K1 < K2 →
      pumpA ρ Na1 K1 < pumpA ρ Na2 K1 ∧ pumpA ρ Na2 K1 < pumpA ρ Na2 K2) ∧
    (∀ ρB Na_i K_e : ℝ, 0 < ρB → 0 < Na_i → 0 < K_e →
      0 < pumpB ρB Na_i K_e ∧
      pumpB ρB Na_i K_e < ρB ∧
      pumpB ρB 10 ((7 : ℝ) / 2) = ρB / 32) ∧
    (∀ ρB Na1 Na2 K1 K2 : ℝ, 0 < ρB → 0 < Na1 → Na1 < Na2 → 0 < K1 → K1 < K2 →
      pumpB ρB Na1 K1 < pumpB ρB Na2 K1 ∧ pumpB ρB Na2 K1 < pumpB ρB Na2 K2) ∧
    (∀ n δ : ℝ,
      hSig n = 1 / (1 + Real.exp ((13 : ℝ) / 2 * (n - (7 : ℝ) / 20))) ∧
      0 < hSig n ∧ hSig n < 1 ∧
      hSig ((7 : ℝ) / 20) = 1 / 2 ∧
      hSig ((7 : ℝ) / 20 + δ) + hSig ((7 : ℝ) / 20 - δ) = 1) ∧
    (∀ n1 n2 : ℝ, n1 < n2 → hSig n2 < hSig n1) ∧
    (∀ (p : IonModelParams) (χ I_Na I_K I_Cl I_p Na_i0 K_i0 Cl_i0 V0 K_i Cl_i V : ℝ)
      (hχ : 0 < χ),
      let p' : IonModelParams :=
        { p with gamma_eff := χ * p.gamma_eff, gamma_pos := mul_pos hχ p.gamma_pos }
      dNaiDt p' I_Na I_p / χ = dNaiDt p I_Na I_p ∧
      dKiDt p' I_K I_p / χ = dKiDt p I_K I_p ∧
      dCliDt p' I_Cl / χ = dCliDt p I_Cl ∧
      reducedNai p' (χ * Na_i0) (χ * K_i0) (χ * Cl_i0) V0 (χ * K_i) (χ * Cl_i) V / χ =
        reducedNai p Na_i0 K_i0 Cl_i0 V0 K_i Cl_i V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ Na_i K_e hρ
    set e1 := Real.exp ((25 - Na_i) / 3)
    set e2 := Real.exp ((11 : ℝ) / 2 - K_e)
    have he1 : 0 < e1 := Real.exp_pos _
    have he2 : 0 < e2 := Real.exp_pos _
    have hd1 : 1 < 1 + e1 := by linarith
    have hd2 : 1 < 1 + e2 := by linarith
    have hprod_gt : 1 < (1 + e1) * (1 + e2) := by nlinarith
    have hprod_pos : 0 < (1 + e1) * (1 + e2) := by linarith
    refine ⟨?_, ?_, hasDerivAt_pumpA_Nai ρ Na_i K_e, ?_,
            hasDerivAt_pumpA_Ke ρ Na_i K_e, ?_, ?_⟩
    · unfold pumpA pumpAFactor; positivity
    · unfold pumpA pumpAFactor
      have hf : (1 + e1)⁻¹ * (1 + e2)⁻¹ < 1 := by
        rw [← mul_inv, inv_lt_one_iff₀]
        exact Or.inr hprod_gt
      nlinarith
    · unfold pumpADerivNai; positivity
    · unfold pumpADerivKe; positivity
    · unfold pumpA pumpAFactor
      have hgap :
          1 - (1 + e1)⁻¹ * (1 + e2)⁻¹ = (e1 + e2 + e1 * e2) / ((1 + e1) * (1 + e2)) := by
        have h1ne : 1 + e1 ≠ 0 := by linarith
        have h2ne : 1 + e2 ≠ 0 := by linarith
        field_simp [h1ne, h2ne]; ring
      have hle : (e1 + e2 + e1 * e2) / ((1 + e1) * (1 + e2)) ≤ e1 + e2 := by
        rw [div_le_iff₀ hprod_pos]
        nlinarith [mul_pos he1 he2]
      have hrew : ρ - ρ * ((1 + e1)⁻¹ * (1 + e2)⁻¹) = ρ * (1 - (1 + e1)⁻¹ * (1 + e2)⁻¹) := by ring
      rw [hrew, hgap]
      exact mul_le_mul_of_nonneg_left hle (le_of_lt hρ)
  · intro ρ Na1 Na2 K1 K2 hρ hNa hK
    unfold pumpA pumpAFactor
    have hNa_exp : Real.exp ((25 - Na2) / 3) < Real.exp ((25 - Na1) / 3) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hK_exp : Real.exp ((11 : ℝ) / 2 - K2) < Real.exp ((11 : ℝ) / 2 - K1) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h1 : (1 + Real.exp ((25 - Na1) / 3))⁻¹ < (1 + Real.exp ((25 - Na2) / 3))⁻¹ :=
      inv_strictAnti₀ (by linarith [Real.exp_pos ((25 - Na2) / 3)]) (by linarith)
    have h2 : (1 + Real.exp ((11 : ℝ) / 2 - K1))⁻¹ < (1 + Real.exp ((11 : ℝ) / 2 - K2))⁻¹ :=
      inv_strictAnti₀ (by linarith [Real.exp_pos ((11 : ℝ) / 2 - K2)]) (by linarith)
    have hpK1 : 0 < (1 + Real.exp ((11 : ℝ) / 2 - K1))⁻¹ := by
      have := Real.exp_pos ((11 : ℝ) / 2 - K1); positivity
    have hpNa2 : 0 < (1 + Real.exp ((25 - Na2) / 3))⁻¹ := by
      have := Real.exp_pos ((25 - Na2) / 3); positivity
    exact ⟨mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 hpK1) hρ,
           mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 hpNa2) hρ⟩
  · intro ρB Na_i K_e hρB hNa hK
    unfold pumpB pumpBFactor
    have h1 : 1 < 1 + ((7 : ℝ) / 2) / K_e := by
      have := div_pos (by norm_num : (0 : ℝ) < 7 / 2) hK; linarith
    have h2 : 1 < 1 + 10 / Na_i := by
      have := div_pos (by norm_num : (0 : ℝ) < 10) hNa; linarith
    have h1sq : 1 < (1 + ((7 : ℝ) / 2) / K_e) ^ 2 := by nlinarith
    have h2cu : 1 < (1 + 10 / Na_i) ^ 3 := by
      have hsq : 1 < (1 + 10 / Na_i) ^ 2 := by nlinarith
      nlinarith
    have hprod : 1 < (1 + ((7 : ℝ) / 2) / K_e) ^ 2 * (1 + 10 / Na_i) ^ 3 := by nlinarith
    refine ⟨by positivity, ?_, by norm_num; ring⟩
    have hf : ((1 + ((7 : ℝ) / 2) / K_e) ^ 2)⁻¹ * ((1 + 10 / Na_i) ^ 3)⁻¹ < 1 := by
      rw [← mul_inv, inv_lt_one_iff₀]
      exact Or.inr hprod
    nlinarith
  · intro ρB Na1 Na2 K1 K2 hρB hNa1 hNa hK1 hK
    unfold pumpB pumpBFactor
    have hNa2 : 0 < Na2 := lt_trans hNa1 hNa
    have hK2 : 0 < K2 := lt_trans hK1 hK
    have ha : 1 + 10 / Na2 < 1 + 10 / Na1 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 10) hNa1 hNa; linarith
    have hb : 1 + ((7 : ℝ) / 2) / K2 < 1 + ((7 : ℝ) / 2) / K1 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 7 / 2) hK1 hK; linarith
    have ha3 : (1 + 10 / Na2) ^ 3 < (1 + 10 / Na1) ^ 3 :=
      pow_lt_pow_left₀ ha (by positivity) (by norm_num)
    have hb2 : (1 + ((7 : ℝ) / 2) / K2) ^ 2 < (1 + ((7 : ℝ) / 2) / K1) ^ 2 :=
      pow_lt_pow_left₀ hb (by positivity) (by norm_num)
    have hinvNa : ((1 + 10 / Na1) ^ 3)⁻¹ < ((1 + 10 / Na2) ^ 3)⁻¹ :=
      inv_strictAnti₀ (by positivity) ha3
    have hinvK : ((1 + ((7 : ℝ) / 2) / K1) ^ 2)⁻¹ < ((1 + ((7 : ℝ) / 2) / K2) ^ 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hb2
    exact ⟨mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hinvNa (by positivity)) hρB,
           mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hinvK (by positivity)) hρB⟩
  · intro n δ
    have hrew : ∀ x : ℝ, hSig x = 1 / (1 + Real.exp ((13 : ℝ) / 2 * (x - (7 : ℝ) / 20))) := by
      intro x
      unfold hSig
      have harg : -(13 : ℝ) / 2 * (x - (7 : ℝ) / 20) = -((13 : ℝ) / 2 * (x - (7 : ℝ) / 20)) := by
        ring
      rw [harg, Real.exp_neg]
      have he : 0 < Real.exp ((13 : ℝ) / 2 * (x - (7 : ℝ) / 20)) := Real.exp_pos _
      have he_ne := ne_of_gt he
      have hd1 : 1 + (Real.exp ((13 : ℝ) / 2 * (x - (7 : ℝ) / 20)))⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + Real.exp ((13 : ℝ) / 2 * (x - (7 : ℝ) / 20)) ≠ 0 := by positivity
      field_simp [he_ne, hd1, hd2]
      ring
    refine ⟨hrew n, ?_, ?_, ?_, ?_⟩
    · rw [hrew n]; positivity
    · rw [hrew n]
      have he : 0 < Real.exp ((13 : ℝ) / 2 * (n - (7 : ℝ) / 20)) := Real.exp_pos _
      rw [div_lt_one (by linarith)]
      linarith
    · rw [hrew ((7 : ℝ) / 20)]; norm_num
    · rw [hrew ((7 : ℝ) / 20 + δ), hrew ((7 : ℝ) / 20 - δ)]
      have h1 : (13 : ℝ) / 2 * ((7 : ℝ) / 20 + δ - (7 : ℝ) / 20) = (13 : ℝ) / 2 * δ := by ring
      have h2 : (13 : ℝ) / 2 * ((7 : ℝ) / 20 - δ - (7 : ℝ) / 20) = -((13 : ℝ) / 2 * δ) := by ring
      rw [h1, h2, Real.exp_neg]
      have he : 0 < Real.exp ((13 : ℝ) / 2 * δ) := Real.exp_pos _
      have he_ne := ne_of_gt he
      have hd1 : 1 + Real.exp ((13 : ℝ) / 2 * δ) ≠ 0 := by positivity
      have hd2 : 1 + (Real.exp ((13 : ℝ) / 2 * δ))⁻¹ ≠ 0 := by positivity
      field_simp [he_ne, hd1, hd2]
      ring
  · intro n1 n2 hlt
    unfold hSig
    have hexp : Real.exp (-(13 : ℝ) / 2 * (n2 - (7 : ℝ) / 20)) <
        Real.exp (-(13 : ℝ) / 2 * (n1 - (7 : ℝ) / 20)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hdiv : 1 / (1 + Real.exp (-(13 : ℝ) / 2 * (n1 - (7 : ℝ) / 20))) <
        1 / (1 + Real.exp (-(13 : ℝ) / 2 * (n2 - (7 : ℝ) / 20))) :=
      div_lt_div_of_pos_left one_pos
        (by linarith [Real.exp_pos (-(13 : ℝ) / 2 * (n2 - (7 : ℝ) / 20))]) (by linarith)
    linarith
  · intro p χ I_Na I_K I_Cl I_p Na_i0 K_i0 Cl_i0 V0 K_i Cl_i V hχ
    dsimp only
    unfold dNaiDt dKiDt dCliDt reducedNai capCoupling
    have hχ_ne := ne_of_gt hχ
    have hwi_ne := ne_of_gt p.omega_i_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hχ_ne, hwi_ne]
    · field_simp [hχ_ne, hwi_ne]
    · field_simp [hχ_ne, hwi_ne]
    · field_simp [hχ_ne, hwi_ne]

/-! ### Suite 4: Thermodynamic Donnan Equilibrium (`rho = 0`) & Verbatim Erratum 5 -/

/-- **Theorem 4 (Thermodynamic Donnan Equilibrium With & Without Chloride and Verbatim Erratum 5;
    pp. 4-5, 11; Fig. 5)**:
    1. Zero-pump Donnan characterization (`I_p = 0, I_app = 0`): for positive conductances
       `g_Na, g_K, g_Cl > 0`, the system is at equilibrium iff `E_Na = E_K = E_Cl = V`.
    2. Exact closed-form Donnan ratio WITHOUT chloride (volume-ratio invariant!):
       `Na_i(r) + K_i(r) = Na_i0 + K_i0 <-> r = (Na_e0 + K_e0)/(Na_i0 + K_i0)` for all `alpha > 0`,
       and `r_noCl < 1 <-> Na_e0 + K_e0 < Na_i0 + K_i0`.
    3. Dynamic-chloride Donnan equilibrium: `donnanBalanceWithCl` is strictly decreasing on `r > 0`
       (uniqueness!) and has a unique explicit positive root `r_withCl = donnanRatioWithCl`
       whenever `alpha * Q_0 < M_cat`.
    4. **General Theorem + Verbatim Erratum 5 (p. 11 "raises" vs. "lowers" refutation)**:
       Whenever initial chloride is below its no-Cl Donnan ratio (`Cl_i0 / Cl_e0 < r_noCl`,
       equivalently `E_Cl^0 < V_D^{noCl}`), dynamic chloride strictly **lowers** the Donnan ratio
       `r_withCl < r_noCl` and strictly **lowers** the Donnan potential
       `V_D^{withCl} < V_D^{noCl}`, while simultaneously enforcing `Delta Cl_e < 0` and
       `Delta(Na_e + K_e) < 0`.
    5. Concrete Table 1-2 witness (`alpha = 3`, `M_cat = 597.97`, `M_Cl = 152.98`, `Q_0 = 148.33`):
       `3/4 < r_noCl < 4/5` and `39/100 < r_withCl < 2/5`, proving
       `V_D^{noCl} - V_D^{withCl} > 15 mV` (`18.17 mV` exact; `-24.63 mV < -6.45 mV`), directly
       refuting p. 11's verbatim sentence stating that chloride "raises" the Donnan equilibrium
       potential. -/
theorem solution_donnan_equilibrium_and_erratum5 :
    (∀ (p : IonModelParams) (g_Na g_K g_Cl V E_Na E_K E_Cl : ℝ),
      0 < g_Na → 0 < g_K → 0 < g_Cl →
      (dNaiDt p (nernstCurrent g_Na V E_Na) 0 = 0 ∧
       dKiDt p (nernstCurrent g_K V E_K) 0 = 0 ∧
       dCliDt p (nernstCurrent g_Cl V E_Cl) = 0 ∧
       dVDtIon p (nernstCurrent g_Na V E_Na) (nernstCurrent g_K V E_K)
         (nernstCurrent g_Cl V E_Cl) 0 0 = 0 ↔
       E_Na = V ∧ E_K = V ∧ E_Cl = V)) ∧
    (∀ Na_i0 Na_e0 K_i0 K_e0 α r : ℝ,
      0 < Na_i0 + K_i0 → 0 < Na_e0 + K_e0 → 0 < α → 0 < r →
      (donnanCationICS (totalPoolECS α Na_i0 Na_e0) α r +
         donnanCationICS (totalPoolECS α K_i0 K_e0) α r = Na_i0 + K_i0 ↔
         r = donnanRatioNoCl Na_i0 Na_e0 K_i0 K_e0) ∧
      (donnanRatioNoCl Na_i0 Na_e0 K_i0 K_e0 < 1 ↔ Na_e0 + K_e0 < Na_i0 + K_i0)) ∧
    (∀ M_cat M_Cl α Q_0 : ℝ,
      0 < M_cat → 0 < M_Cl → 0 < α → 0 < Q_0 → α * Q_0 < M_cat →
      0 < donnanRatioWithCl M_cat M_Cl α Q_0 ∧
      donnanBalanceWithCl M_cat M_Cl α Q_0 (donnanRatioWithCl M_cat M_Cl α Q_0) = 0 ∧
      (∀ r : ℝ, 0 < r → donnanBalanceWithCl M_cat M_Cl α Q_0 r = 0 →
        r = donnanRatioWithCl M_cat M_Cl α Q_0)) ∧
    (∀ (VT α Na_i0 Na_e0 K_i0 K_e0 Cl_i0 Cl_e0 : ℝ),
      0 < VT → 0 < α → 0 < Na_i0 + K_i0 → 0 < Na_e0 + K_e0 →
      0 < Cl_i0 → 0 < Cl_e0 → 0 < Na_i0 + K_i0 - Cl_i0 →
      Cl_i0 / Cl_e0 < donnanRatioNoCl Na_i0 Na_e0 K_i0 K_e0 →
      let M_cat := totalPoolECS α Na_i0 Na_e0 + totalPoolECS α K_i0 K_e0
      let M_Cl := totalPoolECS α Cl_i0 Cl_e0
      let Q_0 := Na_i0 + K_i0 - Cl_i0
      let r_no := donnanRatioNoCl Na_i0 Na_e0 K_i0 K_e0
      let r_cl := donnanRatioWithCl M_cat M_Cl α Q_0
      r_cl < r_no ∧
      VT * Real.log r_cl < VT * Real.log r_no ∧
      donnanAnionECS M_Cl α r_cl < Cl_e0 ∧
      donnanCationECS M_cat α r_cl < Na_e0 + K_e0) ∧
    (let α : ℝ := 3
      let M_cat := totalPoolECS α witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0 +
        totalPoolECS α witnessTable1Conc.K_i0 witnessTable1Conc.K_e0
      let M_Cl := totalPoolECS α witnessTable1Conc.Cl_i0 witnessTable1Conc.Cl_e0
      let Q_0 := witnessTable1Conc.Na_i0 + witnessTable1Conc.K_i0 - witnessTable1Conc.Cl_i0
      let r_no := donnanRatioNoCl witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
        witnessTable1Conc.K_i0 witnessTable1Conc.K_e0
      let r_cl := donnanRatioWithCl M_cat M_Cl α Q_0
      (3 : ℝ) / 4 < r_no ∧ r_no < 4 / 5 ∧
      (39 : ℝ) / 100 < r_cl ∧ r_cl < 2 / 5 ∧
      r_cl < r_no ∧
      (15 : ℝ) < paperVT * Real.log r_no - paperVT * Real.log r_cl) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p g_Na g_K g_Cl V E_Na E_K E_Cl hgNa hgK hgCl
    unfold dNaiDt dKiDt dCliDt dVDtIon nernstCurrent
    have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
    constructor
    · rintro ⟨h1, h2, h3, _⟩
      have hNa0 : g_Na * (V - E_Na) = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd (neg_eq_zero.mp h) hcoeff
        · linarith
      have hK0 : g_K * (V - E_K) = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd (neg_eq_zero.mp h) hcoeff
        · linarith
      have hCl0 : g_Cl * (V - E_Cl) = 0 := (mul_eq_zero.mp h3).resolve_left hcoeff
      have e1 : V - E_Na = 0 := (mul_eq_zero.mp hNa0).resolve_left (ne_of_gt hgNa)
      have e2 : V - E_K = 0 := (mul_eq_zero.mp hK0).resolve_left (ne_of_gt hgK)
      have e3 : V - E_Cl = 0 := (mul_eq_zero.mp hCl0).resolve_left (ne_of_gt hgCl)
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
  · intro Na_i0 Na_e0 K_i0 K_e0 α r hSi hSe hα hr
    unfold donnanCationICS totalPoolECS donnanRatioNoCl
    have hd : α + r ≠ 0 := ne_of_gt (by linarith)
    have hSi_ne := ne_of_gt hSi
    constructor
    · constructor
      · intro h
        field_simp [hd, hSi_ne] at h ⊢
        nlinarith
      · intro h
        field_simp [hd, hSi_ne] at h ⊢
        nlinarith
    · exact div_lt_one hSi
  · intro M_cat M_Cl α Q_0 hMc hMCl hα hQ0 hgap
    obtain ⟨hr_pos, hbal⟩ := donnanRatioWithCl_spec hMc hMCl hα hQ0 hgap
    refine ⟨hr_pos, hbal, ?_⟩
    intro r hr hbr
    rcases lt_trichotomy r (donnanRatioWithCl M_cat M_Cl α Q_0) with hlt | rfl | hgt
    · have := donnanBalanceWithCl_strictAnti Q_0 hMc hMCl hα hr hlt
      linarith
    · rfl
    · have := donnanBalanceWithCl_strictAnti Q_0 hMc hMCl hα hr_pos hgt
      linarith
  · intro VT α Na_i0 Na_e0 K_i0 K_e0 Cl_i0 Cl_e0 hVT hα hSi hSe hCli hCle hQ0 hClLt
    dsimp only
    set M_cat := totalPoolECS α Na_i0 Na_e0 + totalPoolECS α K_i0 K_e0
    set M_Cl := totalPoolECS α Cl_i0 Cl_e0
    set Q_0 := Na_i0 + K_i0 - Cl_i0
    set r_no := donnanRatioNoCl Na_i0 Na_e0 K_i0 K_e0
    set r_cl := donnanRatioWithCl M_cat M_Cl α Q_0
    have hM_cat_eq : M_cat = α * (Na_i0 + K_i0) + (Na_e0 + K_e0) := by
      unfold M_cat totalPoolECS; ring
    have hMc_pos : 0 < M_cat := by rw [hM_cat_eq]; positivity
    have hMCl_pos : 0 < M_Cl := by unfold M_Cl totalPoolECS; positivity
    have hgap : α * Q_0 < M_cat := by
      rw [hM_cat_eq]
      have : α * Q_0 = α * (Na_i0 + K_i0) - α * Cl_i0 := by unfold Q_0; ring
      nlinarith
    obtain ⟨hr_cl_pos, hbal_cl⟩ := donnanRatioWithCl_spec hMc_pos hMCl_pos hα hQ0 hgap
    change 0 < r_cl at hr_cl_pos
    change donnanBalanceWithCl M_cat M_Cl α Q_0 r_cl = 0 at hbal_cl
    have hr_no_pos : 0 < r_no := div_pos hSe hSi
    have hcat_at_no : M_cat / (α + r_no) = Na_i0 + K_i0 := by
      rw [hM_cat_eq]
      unfold r_no donnanRatioNoCl
      have hSi_ne := ne_of_gt hSi
      have hd_ne : α + (Na_e0 + K_e0) / (Na_i0 + K_i0) ≠ 0 := ne_of_gt (by positivity)
      field_simp [hSi_ne, hd_ne]
    have hcl_gt_at_no : Cl_i0 < r_no * M_Cl / (α * r_no + 1) := by
      have hden : 0 < α * r_no + 1 := by positivity
      rw [lt_div_iff₀ hden]
      have hMCl_eq : M_Cl = α * Cl_i0 + Cl_e0 := rfl
      rw [hMCl_eq]
      have hlt_mul : Cl_i0 < r_no * Cl_e0 := by
        have := (div_lt_iff₀ hCle).mp hClLt
        linarith
      nlinarith
    have hF_at_no_neg : donnanBalanceWithCl M_cat M_Cl α Q_0 r_no < 0 := by
      unfold donnanBalanceWithCl
      rw [hcat_at_no]
      change Na_i0 + K_i0 - r_no * M_Cl / (α * r_no + 1) - (Na_i0 + K_i0 - Cl_i0) < 0
      linarith
    have hr_lt : r_cl < r_no := by
      by_contra hge
      have hle : r_no ≤ r_cl := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [heq] at hF_at_no_neg; linarith
      · have := donnanBalanceWithCl_strictAnti Q_0 hMc_pos hMCl_pos hα hr_no_pos hgt
        linarith
    have hV_lt : VT * Real.log r_cl < VT * Real.log r_no :=
      mul_lt_mul_of_pos_left (Real.log_lt_log hr_cl_pos hr_lt) hVT
    have hcat_ecs_no : donnanCationECS M_cat α r_no = Na_e0 + K_e0 := by
      unfold donnanCationECS
      rw [hM_cat_eq]
      unfold r_no donnanRatioNoCl
      have hSi_ne := ne_of_gt hSi
      have hd_ne : α + (Na_e0 + K_e0) / (Na_i0 + K_i0) ≠ 0 := ne_of_gt (by positivity)
      field_simp [hSi_ne, hd_ne]
    have hcat_ecs_lt : donnanCationECS M_cat α r_cl < Na_e0 + K_e0 := by
      rw [← hcat_ecs_no]
      unfold donnanCationECS
      have hd1 : 0 < α + r_cl := by linarith
      have hd2 : 0 < α + r_no := by linarith
      rw [div_lt_div_iff₀ hd1 hd2]
      have hdiff : r_no * M_cat * (α + r_cl) - r_cl * M_cat * (α + r_no) = α * M_cat * (r_no - r_cl) := by
        ring
      have hpos : 0 < α * M_cat * (r_no - r_cl) := mul_pos (mul_pos hα hMc_pos) (sub_pos.mpr hr_lt)
      linarith
    have hcat_ics_gt : Na_i0 + K_i0 < M_cat / (α + r_cl) := by
      rw [← hcat_at_no]
      exact div_lt_div_of_pos_left hMc_pos (by linarith) (by linarith)
    have hCli_gt : Cl_i0 < donnanAnionICS M_Cl α r_cl := by
      unfold donnanAnionICS
      unfold donnanBalanceWithCl at hbal_cl
      have : r_cl * M_Cl / (α * r_cl + 1) = M_cat / (α + r_cl) - Q_0 := by linarith
      rw [this]
      change Cl_i0 < M_cat / (α + r_cl) - (Na_i0 + K_i0 - Cl_i0)
      linarith
    have hCle_lt : donnanAnionECS M_Cl α r_cl < Cl_e0 := by
      have hmass : α * donnanAnionICS M_Cl α r_cl + donnanAnionECS M_Cl α r_cl = M_Cl := by
        unfold donnanAnionICS donnanAnionECS
        have hd : α * r_cl + 1 ≠ 0 := ne_of_gt (by positivity)
        field_simp [hd]
      have hMCl_eq : M_Cl = α * Cl_i0 + Cl_e0 := rfl
      nlinarith
    exact ⟨hr_lt, hV_lt, hCle_lt, hcat_ecs_lt⟩
  · dsimp only
    set α : ℝ := 3
    set M_cat := totalPoolECS α witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0 +
      totalPoolECS α witnessTable1Conc.K_i0 witnessTable1Conc.K_e0
    set M_Cl := totalPoolECS α witnessTable1Conc.Cl_i0 witnessTable1Conc.Cl_e0
    set Q_0 := witnessTable1Conc.Na_i0 + witnessTable1Conc.K_i0 - witnessTable1Conc.Cl_i0
    set r_no := donnanRatioNoCl witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
      witnessTable1Conc.K_i0 witnessTable1Conc.K_e0
    set r_cl := donnanRatioWithCl M_cat M_Cl α Q_0
    have hMc : 0 < M_cat := by unfold M_cat totalPoolECS witnessTable1Conc α; norm_num
    have hMCl : 0 < M_Cl := by unfold M_Cl totalPoolECS witnessTable1Conc α; norm_num
    have hα : 0 < α := by norm_num
    have hQ0 : 0 < Q_0 := by unfold Q_0 witnessTable1Conc; norm_num
    have hgap : α * Q_0 < M_cat := by unfold M_cat Q_0 totalPoolECS witnessTable1Conc α; norm_num
    obtain ⟨hr_cl_pos, hbal_cl⟩ := donnanRatioWithCl_spec hMc hMCl hα hQ0 hgap
    change 0 < r_cl at hr_cl_pos
    change donnanBalanceWithCl M_cat M_Cl α Q_0 r_cl = 0 at hbal_cl
    have hr_no_lo : (3 : ℝ) / 4 < r_no := by unfold r_no donnanRatioNoCl witnessTable1Conc; norm_num
    have hr_no_hi : r_no < 4 / 5 := by unfold r_no donnanRatioNoCl witnessTable1Conc; norm_num
    have hF_lo : 0 < donnanBalanceWithCl M_cat M_Cl α Q_0 ((39 : ℝ) / 100) := by
      unfold donnanBalanceWithCl M_cat M_Cl Q_0 totalPoolECS witnessTable1Conc α; norm_num
    have hF_hi : donnanBalanceWithCl M_cat M_Cl α Q_0 ((2 : ℝ) / 5) < 0 := by
      unfold donnanBalanceWithCl M_cat M_Cl Q_0 totalPoolECS witnessTable1Conc α; norm_num
    have hr_cl_lo : (39 : ℝ) / 100 < r_cl := by
      by_contra hle
      have hle' : r_cl ≤ 39 / 100 := le_of_not_gt hle
      rcases eq_or_lt_of_le hle' with heq | hlt
      · rw [heq] at hbal_cl; linarith
      · have := donnanBalanceWithCl_strictAnti Q_0 hMc hMCl hα hr_cl_pos hlt
        linarith
    have hr_cl_hi : r_cl < 2 / 5 := by
      by_contra hge
      have hge' : 2 / 5 ≤ r_cl := le_of_not_gt hge
      rcases eq_or_lt_of_le hge' with heq | hgt
      · rw [← heq] at hbal_cl; linarith
      · have := donnanBalanceWithCl_strictAnti Q_0 hMc hMCl hα (by norm_num : (0 : ℝ) < 2 / 5) hgt
        linarith
    have hr_lt : r_cl < r_no := by linarith
    have hratio_gt : (15 : ℝ) / 8 < r_no / r_cl := by
      rw [lt_div_iff₀ hr_cl_pos]
      nlinarith
    have hexp_3_5_lt : Real.exp ((3 : ℝ) / 5) < (15 : ℝ) / 8 := by
      apply pow_lt_pow_cancel (n := 5) (by norm_num : (0 : ℝ) ≤ 15 / 8)
      rw [exp_pow_eq_exp_one_pow ((3 : ℝ) / 5) 5 3 (by norm_num)]
      have h1 : (Real.exp 1) ^ 3 < ((2719 : ℝ) / 1000) ^ 3 :=
        pow_lt_pow_left₀ exp_one_lt_2719 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have h2 : ((2719 : ℝ) / 1000) ^ 3 < ((15 : ℝ) / 8) ^ 5 := by norm_num
      linarith
    have hlog_gt : (3 : ℝ) / 5 < Real.log (r_no / r_cl) := by
      rw [Real.lt_log_iff_exp_lt (div_pos (by linarith) hr_cl_pos)]
      linarith
    have hlog_sub : Real.log r_no - Real.log r_cl = Real.log (r_no / r_cl) :=
      (Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hr_cl_pos)).symm
    have hVgap : (15 : ℝ) < paperVT * Real.log r_no - paperVT * Real.log r_cl := by
      have hfact : paperVT * Real.log r_no - paperVT * Real.log r_cl =
          paperVT * Real.log (r_no / r_cl) := by
        rw [← mul_sub, hlog_sub]
      rw [hfact]
      unfold paperVT
      nlinarith
    exact ⟨hr_no_lo, hr_no_hi, hr_cl_lo, hr_cl_hi, hr_lt, hVgap⟩

/-! ### Suite 5: Slow-Manifold Equilibrium, Leak-Only Ceiling, Buffering & Fixed-Leak Theorems -/

/-- **Theorem 5 (Slow-Manifold Equilibrium Bracket, Necessity of Gated Channels for FES,
    Glial/Vascular K+ Buffering Monostability & Fixed-Leak Prohibition; Eqs. 30-31, 35; pp. 7-11)**:
    1. Strict Nernst bracket at every pumped steady state: for positive conductances
       `g_Na, g_K, g_Cl > 0` and positive pump current `I_p > 0`, equilibrium implies
       `E_K < V < E_Na`, `V = E_Cl`, and exact 3:2 balance `2 I_Na + 3 I_K = 0`.
    2. Quantitative leak-only pump-rate ceiling (p. 9, Fig. 5 insets): if `g_Na (V - E_Na) +
       3 rho p_act = 0` with `0 < p_min <= p_act` and `0 < E_Na - V <= DeltaE`, then
       `rho <= g_Na * DeltaE / (3 * p_min)`. Concretely, for Table 1's leak-only sodium
       conductance `g_Na^l = 0.0175 mS/cm^2` near FES (`DeltaE = 20 mV`, `p_min = 1/2`),
       `g_Na^l * 20 / (3 * (1/2)) = 7 / 30 < 1 / 4 < 5.25 = rho_phys`, proving that leak-only
       channels cannot sustain physiological pumping in FES (active gated channels are strictly
       necessary for bistability).
    3. Glial/vascular K+ bath buffering theorem (Eqs. 30-31, pp. 7-8, 14): for any `lam > 0`,
       every equilibrium (`dK_i/dt = 0` and `dK_e/dt = 0`) of the buffered system strictly satisfies
       `K_e = K_reg`; hence no FES state with `K_e > 40 mM` can be a fixed point when `K_reg = 4 mM`,
       and the buffering term satisfies the strict dissipative pull
       `(K_e - K_reg) * I_reg = -lam * (K_e - K_reg)^2 < 0` whenever `K_e != K_reg`.
    4. Kager et al. fixed-leak prohibition theorem (Eq. 35, p. 11): adding `I_{leak,f} = g_{leak}
       (V + 70)` (`g_{leak} > 0`) without an associated ion species forces `V = -70 mV` at every
       equilibrium, ruling out depolarized FES fixed points (`V != -70 mV`). -/
theorem solution_slow_manifold_leak_only_and_buffering :
    (∀ (p : IonModelParams) (g_Na g_K g_Cl V E_Na E_K E_Cl I_p : ℝ),
      0 < g_Na → 0 < g_K → 0 < g_Cl → 0 < I_p →
      dNaiDt p (nernstCurrent g_Na V E_Na) I_p = 0 →
      dKiDt p (nernstCurrent g_K V E_K) I_p = 0 →
      dCliDt p (nernstCurrent g_Cl V E_Cl) = 0 →
      E_K < V ∧ V < E_Na ∧ V = E_Cl ∧
      2 * nernstCurrent g_Na V E_Na + 3 * nernstCurrent g_K V E_K = 0) ∧
    ((∀ g_Na V E_Na ρ p_act p_min ΔE : ℝ,
      0 < g_Na → 0 < p_min → p_min ≤ p_act → 0 < E_Na - V → E_Na - V ≤ ΔE →
      nernstCurrent g_Na V E_Na + 3 * ρ * p_act = 0 →
      ρ ≤ g_Na * ΔE / (3 * p_min)) ∧
      paperGNaL * 20 / (3 * ((1 : ℝ) / 2)) = 7 / 30 ∧
      paperGNaL * 20 / (3 * ((1 : ℝ) / 2)) < witnessPublishedBifurcationStats.rhoPhysA) ∧
    ((∀ (p : IonModelParams) (I_K I_p lam K_reg K_e : ℝ),
      0 < lam →
      dKiDt p I_K I_p = 0 →
      dKeDtBuffered p I_K I_p lam K_reg K_e = 0 →
      K_e = K_reg) ∧
      (∀ (p : IonModelParams) (I_K I_p K_e : ℝ),
        (40 : ℝ) < K_e →
        ¬ (dKiDt p I_K I_p = 0 ∧
           dKeDtBuffered p I_K I_p witnessPublishedBifurcationStats.lamBuf
             witnessPublishedBifurcationStats.kRegBuf K_e = 0)) ∧
      (∀ lam K_reg K_e : ℝ, 0 < lam → K_e ≠ K_reg →
        (K_e - K_reg) * kBufferingTerm lam K_reg K_e = -lam * (K_e - K_reg) ^ 2 ∧
        (K_e - K_reg) * kBufferingTerm lam K_reg K_e < 0)) ∧
    (∀ (p : IonModelParams) (I_Na I_K I_Cl I_p g_leak V : ℝ),
      0 < g_leak →
      dNaiDt p I_Na I_p = 0 →
      dKiDt p I_K I_p = 0 →
      dCliDt p I_Cl = 0 →
      dVDtWithFixedLeak p I_Na I_K I_Cl I_p g_leak V 0 = 0 →
      V = -70) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p g_Na g_K g_Cl V E_Na E_K E_Cl I_p hgNa hgK hgCl hIp hNa hK hCl
    simp only [dNaiDt, dKiDt, dCliDt, nernstCurrent] at hNa hK hCl ⊢
    have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
    have h1 : g_Na * (V - E_Na) + 3 * I_p = 0 := by
      rcases mul_eq_zero.mp hNa with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h2 : g_K * (V - E_K) - 2 * I_p = 0 := by
      rcases mul_eq_zero.mp hK with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h3 : g_Cl * (V - E_Cl) = 0 := (mul_eq_zero.mp hCl).resolve_left hcoeff
    have hK_pos : 0 < g_K * (V - E_K) := by linarith
    have hNa_neg : g_Na * (V - E_Na) < 0 := by linarith
    have hVK : 0 < V - E_K := (mul_pos_iff_of_pos_left hgK).mp hK_pos
    have hVNa : V - E_Na < 0 := by nlinarith
    have hVCl : V - E_Cl = 0 := (mul_eq_zero.mp h3).resolve_left (ne_of_gt hgCl)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro g_Na V E_Na ρ p_act p_min ΔE hgNa hpmin hpact hEpos hEle heq
      unfold nernstCurrent at heq
      have hpact_pos : 0 < p_act := lt_of_lt_of_le hpmin hpact
      have hρ_eq : ρ = g_Na * (E_Na - V) / (3 * p_act) := by
        have h3p : 3 * p_act ≠ 0 := ne_of_gt (by positivity)
        field_simp [h3p]
        linarith
      rw [hρ_eq]
      have hnum : g_Na * (E_Na - V) ≤ g_Na * ΔE :=
        mul_le_mul_of_nonneg_left hEle (le_of_lt hgNa)
      have hden : 3 * p_min ≤ 3 * p_act := by linarith
      exact div_le_div₀ (by nlinarith) hnum (by positivity) hden
    · unfold paperGNaL; norm_num
    · unfold paperGNaL witnessPublishedBifurcationStats; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · intro p I_K I_p lam K_reg K_e hlam hKi hKe
      unfold dKiDt at hKi
      have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
      have hIK : I_K - 2 * I_p = 0 := by
        rcases mul_eq_zero.mp hKi with h | h
        · exact absurd (neg_eq_zero.mp h) hcoeff
        · exact h
      unfold dKeDtBuffered kBufferingTerm at hKe
      rw [hIK, mul_zero, zero_add] at hKe
      have hdiff : K_reg - K_e = 0 := (mul_eq_zero.mp hKe).resolve_left (ne_of_gt hlam)
      linarith
    · intro p I_K I_p K_e hKe_gt ⟨hKi, hKe⟩
      unfold dKiDt at hKi
      have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
      have hIK : I_K - 2 * I_p = 0 := by
        rcases mul_eq_zero.mp hKi with h | h
        · exact absurd (neg_eq_zero.mp h) hcoeff
        · exact h
      unfold dKeDtBuffered kBufferingTerm witnessPublishedBifurcationStats at hKe
      rw [hIK, mul_zero, zero_add] at hKe
      have hlam : (27 : ℝ) / 1000000 ≠ 0 := by norm_num
      have hdiff : (4 : ℝ) - K_e = 0 := (mul_eq_zero.mp hKe).resolve_left hlam
      linarith
    · intro lam K_reg K_e hlam hne
      unfold kBufferingTerm
      have heq : (K_e - K_reg) * (lam * (K_reg - K_e)) = -lam * (K_e - K_reg) ^ 2 := by ring
      have hsq_pos : 0 < (K_e - K_reg) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      exact ⟨heq, by rw [heq]; nlinarith⟩
  · intro p I_Na I_K I_Cl I_p g_leak V hgl hNa hK hCl hV
    simp only [dNaiDt, dKiDt, dCliDt, dVDtWithFixedLeak, fixedLeakCurrent] at hNa hK hCl hV
    have hcoeff : p.gamma_eff / p.omega_i ≠ 0 := ne_of_gt (div_pos p.gamma_pos p.omega_i_pos)
    have hCm_ne : (1 : ℝ) / p.Cm ≠ 0 := ne_of_gt (div_pos one_pos p.Cm_pos)
    have h1 : I_Na + 3 * I_p = 0 := by
      rcases mul_eq_zero.mp hNa with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h2 : I_K - 2 * I_p = 0 := by
      rcases mul_eq_zero.mp hK with h | h
      · exact absurd (neg_eq_zero.mp h) hcoeff
      · exact h
    have h3 : I_Cl = 0 := (mul_eq_zero.mp hCl).resolve_left hcoeff
    have h4 : I_Na + I_K + I_Cl + I_p + g_leak * (V + 70) - 0 = 0 := by
      rcases mul_eq_zero.mp hV with h | h
      · exact absurd (neg_eq_zero.mp h) hCm_ne
      · exact h
    have hleak : g_leak * (V + 70) = 0 := by linarith
    have hV70 : V + 70 = 0 := (mul_eq_zero.mp hleak).resolve_left (ne_of_gt hgl)
    linarith

/-! ### Suite 6: Goldman-Hodgkin-Katz (GHK) Current Theory & Verbatim Erratum 4 -/

/-- **Theorem 6 (GHK–Nernst Equivalence, Unit-Free Ratio & Verbatim Erratum 4; Eqs. 32-33,
    Table 4, pp. 8-9)**:
    1. Exact GHK–Nernst reversal-potential equivalence: for `V != 0`, `VT, c_i, c_e > 0`,
       `ghkCationFlux VT V c_i c_e = 0 <-> V = nernstPotential VT 1 c_e c_i`.
    2. Exact GHK–Nernst driving-force sign equivalence: for `V != 0`, `VT, c_i, c_e > 0`,
       `ghkCationFlux VT V c_i c_e > 0 <-> V > E_ion` and
       `ghkCationFlux VT V c_i c_e < 0 <-> V < E_ion`.
    3. Exact cancellation of Faraday's constant and all unit conversion factors `F_scale != 0`
       in the Na+/K+ permeability-to-conductance conversion ratio
       `ghkPermPerCond F_scale VT V Na_i Na_e / ghkPermPerCond F_scale VT V K_i K_e =
       ghkUnitFreeNaKRatio VT V Na_i Na_e K_i K_e`.
    4. **Verbatim Erratum 4 (Table 4 GHK permeability contradiction)**:
       At the Table 1 resting state (`V = -68 mV`, `Na_i = 27`, `Na_e = 120`, `K_i = 130.99`,
       `K_e = 4`, `V_T = 26.64 mV`), the exact unit-free ratio implied by Eq. (32) = Eq. (33)
       satisfies `0 < ghkUnitFreeNaKRatio < 3 / 10` (`0.2272` exact), whereas Table 4's printed
       permeabilities give `(P_Na^g / g_Na^g) / (P_K^g / g_K^g) > 44 / 10` (`4.4712` exact) and
       `(P_Na^l / g_Na^l) / (P_K^l / g_K^l) > 44 / 10` (`4.4632` exact)—a unit-independent
       contradiction exceeding `14x` (`19.68x` exact; swapping `Na`/`K` conversion factors plus
       `10x` unit scaling). -/
theorem solution_ghk_current_and_erratum4 :
    (∀ VT V c_i c_e : ℝ, 0 < VT → V ≠ 0 → 0 < c_i → 0 < c_e →
      (ghkCationFlux VT V c_i c_e = 0 ↔ V = nernstPotential VT 1 c_e c_i) ∧
      (0 < ghkCationFlux VT V c_i c_e ↔ nernstPotential VT 1 c_e c_i < V) ∧
      (ghkCationFlux VT V c_i c_e < 0 ↔ V < nernstPotential VT 1 c_e c_i)) ∧
    (∀ F_scale VT V Na_i Na_e K_i K_e : ℝ,
      F_scale ≠ 0 → 0 < VT → V ≠ 0 →
      V ≠ nernstPotential VT 1 K_e K_i →
      Na_i - Na_e * Real.exp (-V / VT) ≠ 0 →
      K_i - K_e * Real.exp (-V / VT) ≠ 0 →
      ghkPermPerCond F_scale VT V Na_i Na_e / ghkPermPerCond F_scale VT V K_i K_e =
        ghkUnitFreeNaKRatio VT V Na_i Na_e K_i K_e) ∧
    (0 < ghkUnitFreeNaKRatio paperVT (-68) witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
          witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 ∧
     ghkUnitFreeNaKRatio paperVT (-68) witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
       witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 < (3 : ℝ) / 10 ∧
     (44 : ℝ) / 10 < (table4PNaG / paperGNaG) / (table4PKG / paperGKG) ∧
     (44 : ℝ) / 10 < (table4PNaL / paperGNaL) / (table4PKL / paperGKL) ∧
     14 * ghkUnitFreeNaKRatio paperVT (-68) witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
       witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 <
       (table4PNaG / paperGNaG) / (table4PKG / paperGKG)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro VT V c_i c_e hVT hV hi he
    have hfac_pos : 0 < (V / VT) / (1 - Real.exp (-V / VT)) := by
      rcases lt_or_gt_of_ne hV with hVneg | hVpos
      · have hxneg : V / VT < 0 := div_neg_of_neg_of_pos hVneg hVT
        have hexp_gt : 1 < Real.exp (-V / VT) := by
          rw [Real.one_lt_exp_iff]
          have : -V / VT = -(V / VT) := by ring
          rw [this]; linarith
        exact div_pos_of_neg_of_neg hxneg (by linarith)
      · have hxpos : 0 < V / VT := div_pos hVpos hVT
        have hexp_lt : Real.exp (-V / VT) < 1 := by
          rw [Real.exp_lt_one_iff]
          have : -V / VT = -(V / VT) := by ring
          rw [this]; linarith
        exact div_pos hxpos (by linarith)
    have hflux_rew :
        ghkCationFlux VT V c_i c_e =
          ((V / VT) / (1 - Real.exp (-V / VT))) * (c_i - c_e * Real.exp (-V / VT)) := by
      unfold ghkCationFlux; ring
    have hE_rew : nernstPotential VT 1 c_e c_i = VT * Real.log (c_e / c_i) := by
      unfold nernstPotential; rw [div_one]
    have hnum_zero : c_i - c_e * Real.exp (-V / VT) = 0 ↔ V = nernstPotential VT 1 c_e c_i := by
      rw [hE_rew, sub_eq_zero]
      constructor
      · intro h
        have hq : c_e / c_i = Real.exp (V / VT) := by
          have h1 : Real.exp (-V / VT) = (Real.exp (V / VT))⁻¹ := by
            have : -V / VT = -(V / VT) := by ring
            rw [this, Real.exp_neg]
          rw [h1] at h
          have hexp_ne := ne_of_gt (Real.exp_pos (V / VT))
          have hi_ne := ne_of_gt hi
          field_simp [hexp_ne, hi_ne] at h ⊢
          linarith
        rw [hq, Real.log_exp]
        have hVT_ne := ne_of_gt hVT
        field_simp [hVT_ne]
      · intro h
        have h1 : -V / VT = -Real.log (c_e / c_i) := by
          rw [h]
          have hVT_ne := ne_of_gt hVT
          field_simp [hVT_ne]
        rw [h1, Real.exp_neg, Real.exp_log (div_pos he hi)]
        have he_ne := ne_of_gt he
        field_simp [he_ne]
    have hnum_pos : 0 < c_i - c_e * Real.exp (-V / VT) ↔ nernstPotential VT 1 c_e c_i < V := by
      rw [hE_rew, sub_pos]
      have h1 : c_e * Real.exp (-V / VT) < c_i ↔ c_e / c_i < Real.exp (V / VT) := by
        have hneg : -V / VT = -(V / VT) := by ring
        rw [hneg, Real.exp_neg, div_lt_iff₀ hi]
        have hexp : 0 < Real.exp (V / VT) := Real.exp_pos _
        constructor
        · intro h
          have hm := mul_lt_mul_of_pos_right h hexp
          have hcancel : c_e * (Real.exp (V / VT))⁻¹ * Real.exp (V / VT) = c_e := by
            field_simp [ne_of_gt hexp]
          linarith
        · intro h
          have hm := mul_lt_mul_of_pos_right h (inv_pos.mpr hexp)
          have hcancel : Real.exp (V / VT) * c_i * (Real.exp (V / VT))⁻¹ = c_i := by
            field_simp [ne_of_gt hexp]
          linarith
      rw [h1, ← Real.log_lt_iff_lt_exp (div_pos he hi), lt_div_iff₀' hVT]
    have hnum_neg : c_i - c_e * Real.exp (-V / VT) < 0 ↔ V < nernstPotential VT 1 c_e c_i := by
      rw [hE_rew, sub_neg]
      have h1 : c_i < c_e * Real.exp (-V / VT) ↔ Real.exp (V / VT) < c_e / c_i := by
        have hneg : -V / VT = -(V / VT) := by ring
        rw [hneg, Real.exp_neg, lt_div_iff₀ hi]
        have hexp : 0 < Real.exp (V / VT) := Real.exp_pos _
        constructor
        · intro h
          have hm := mul_lt_mul_of_pos_right h hexp
          have hcancel : c_e * (Real.exp (V / VT))⁻¹ * Real.exp (V / VT) = c_e := by
            field_simp [ne_of_gt hexp]
          linarith
        · intro h
          have hm := mul_lt_mul_of_pos_right h (inv_pos.mpr hexp)
          have hcancel : Real.exp (V / VT) * c_i * (Real.exp (V / VT))⁻¹ = c_i := by
            field_simp [ne_of_gt hexp]
          linarith
      rw [h1, ← Real.lt_log_iff_exp_lt (div_pos he hi), div_lt_iff₀' hVT]
    rw [hflux_rew]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_eq_zero, or_iff_right (ne_of_gt hfac_pos), hnum_zero]
    · rw [mul_pos_iff_of_pos_left hfac_pos, hnum_pos]
    · rw [← hnum_neg]
      constructor <;> intro h <;> nlinarith
  · intro F_scale VT V Na_i Na_e K_i K_e hF hVT hV hVK hNa_ne hK_ne
    unfold ghkPermPerCond ghkCationFlux ghkUnitFreeNaKRatio
    have hVT_ne := ne_of_gt hVT
    have hVK_ne : V - nernstPotential VT 1 K_e K_i ≠ 0 := sub_ne_zero.mpr hVK
    have h1m_ne : 1 - Real.exp (-V / VT) ≠ 0 := by
      intro h
      have hexp1 : Real.exp (-V / VT) = 1 := by linarith
      have hlog := congrArg Real.log hexp1
      rw [Real.log_exp, Real.log_one] at hlog
      have hnegV : -V = 0 := (div_eq_zero_iff.mp hlog).resolve_right hVT_ne
      exact hV (by linarith)
    set E := Real.exp (-V / VT)
    have hNa_ne' : Na_i - Na_e * E ≠ 0 := hNa_ne
    have hK_ne' : K_i - K_e * E ≠ 0 := hK_ne
    have h1m_ne' : 1 - E ≠ 0 := h1m_ne
    field_simp [hF, hVT_ne, hV, hVK_ne, hNa_ne', hK_ne', h1m_ne']
  · have ⟨hNaLo, hNaHi⟩ := table1_ENa_bounds
    have ⟨hKLo, hKHi⟩ := table1_EK_bounds
    have ⟨hELo, hEHi⟩ := exp_68_div_VT_bounds
    have harg : -(-68 : ℝ) / paperVT = 68 / paperVT := by ring
    set E := Real.exp (68 / paperVT)
    set ENa := nernstPotential paperVT 1 witnessTable1Conc.Na_e0 witnessTable1Conc.Na_i0
    set EK := nernstPotential paperVT 1 witnessTable1Conc.K_e0 witnessTable1Conc.K_i0
    have hnum1_pos : 0 < ENa + 68 := by linarith
    have hnum1_lt : ENa + 68 < 108 := by linarith
    have hden1_gt : 22 < -68 - EK := by linarith
    have hden1_pos : 0 < -68 - EK := by linarith
    have hnum2_pos : 0 < witnessTable1Conc.K_i0 - witnessTable1Conc.K_e0 * E := by
      unfold witnessTable1Conc; dsimp; linarith
    have hnum2_lt : witnessTable1Conc.K_i0 - witnessTable1Conc.K_e0 * E < 83 := by
      unfold witnessTable1Conc; dsimp; linarith
    have hden2_gt : 1413 < witnessTable1Conc.Na_e0 * E - witnessTable1Conc.Na_i0 := by
      unfold witnessTable1Conc; dsimp; linarith
    have hden2_pos : 0 < witnessTable1Conc.Na_e0 * E - witnessTable1Conc.Na_i0 := by linarith
    have hRatio_eq :
        ghkUnitFreeNaKRatio paperVT (-68) witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
          witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 =
        ((ENa + 68) / (-68 - EK)) *
          ((witnessTable1Conc.K_i0 - witnessTable1Conc.K_e0 * E) /
            (witnessTable1Conc.Na_e0 * E - witnessTable1Conc.Na_i0)) := by
      unfold ghkUnitFreeNaKRatio
      rw [harg]
      change ((-68 - ENa) / (-68 - EK)) *
        ((witnessTable1Conc.K_i0 - witnessTable1Conc.K_e0 * E) /
          (witnessTable1Conc.Na_i0 - witnessTable1Conc.Na_e0 * E)) = _
      have hneg :
          witnessTable1Conc.Na_i0 - witnessTable1Conc.Na_e0 * E =
            -(witnessTable1Conc.Na_e0 * E - witnessTable1Conc.Na_i0) := by ring
      rw [hneg, div_neg]
      ring
    have hR_pos : 0 < ghkUnitFreeNaKRatio paperVT (-68) witnessTable1Conc.Na_i0
        witnessTable1Conc.Na_e0 witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 := by
      rw [hRatio_eq]
      exact mul_pos (div_pos hnum1_pos hden1_pos) (div_pos hnum2_pos hden2_pos)
    have hR_lt : ghkUnitFreeNaKRatio paperVT (-68) witnessTable1Conc.Na_i0
        witnessTable1Conc.Na_e0 witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 < (3 : ℝ) / 10 := by
      rw [hRatio_eq]
      have hf1 : (ENa + 68) / (-68 - EK) < 108 / 22 := by
        rw [div_lt_div_iff₀ hden1_pos (by norm_num : (0 : ℝ) < 22)]; nlinarith
      have hf2 : (witnessTable1Conc.K_i0 - witnessTable1Conc.K_e0 * E) /
          (witnessTable1Conc.Na_e0 * E - witnessTable1Conc.Na_i0) < 83 / 1413 := by
        rw [div_lt_div_iff₀ hden2_pos (by norm_num : (0 : ℝ) < 1413)]; nlinarith
      have hf1_pos : 0 < (ENa + 68) / (-68 - EK) := div_pos hnum1_pos hden1_pos
      have hf2_pos : 0 < (witnessTable1Conc.K_i0 - witnessTable1Conc.K_e0 * E) /
          (witnessTable1Conc.Na_e0 * E - witnessTable1Conc.Na_i0) := div_pos hnum2_pos hden2_pos
      have hprod : ((ENa + 68) / (-68 - EK)) *
          ((witnessTable1Conc.K_i0 - witnessTable1Conc.K_e0 * E) /
            (witnessTable1Conc.Na_e0 * E - witnessTable1Conc.Na_i0)) <
          (108 / 22) * (83 / 1413) :=
        mul_lt_mul'' hf1 hf2 (le_of_lt hf1_pos) (le_of_lt hf2_pos)
      linarith
    have ht4g : (44 : ℝ) / 10 < (table4PNaG / paperGNaG) / (table4PKG / paperGKG) := by
      unfold table4PNaG paperGNaG table4PKG paperGKG; norm_num
    have ht4l : (44 : ℝ) / 10 < (table4PNaL / paperGNaL) / (table4PKL / paperGKL) := by
      unfold table4PNaL paperGNaL table4PKL paperGKL; norm_num
    exact ⟨hR_pos, hR_lt, ht4g, ht4l, by linarith⟩

/-! ### Suite 7: Concrete Biophysical Witnesses, Bifurcation Ordering & Verbatim Erratum 3 -/

/-- **Theorem 7 (Concrete Hubel-Scholl-Dahlem 2014 Witnesses, Bifurcation Ordering, Recovery
    Pump Insufficiency & Verbatim Erratum 3; Tables 1-3, Figs. 2, 6, 7)**:
    1. Table 2 morphological constants & timescale separation: `f = 1/4`, `alpha = 3`,
       `gamma = 922 / 96485 in (9.555e-3, 9.557e-3)`, and capacitive coupling
       `capCoupling = C_m (10 gamma) / omega_i < 5e-5 mM/mV` (`4.424e-5`), confirming the
       5-order-of-magnitude timescale separation and `O(10^{-5})` electroneutrality accuracy.
    2. Complete strict bifurcation ordering of Fig. 2 (`rho_LP1 < rho_HOM3 < rho_physA < rho_HB3
       < rho_HOM1 < rho_HB1 < rho_HOM2 < rho_HB2 < rho_LP2`).
    3. Recovery pump insufficiency across model classes:
       - Baseline model (Fig. 2, Model 6): `rho_HB3 / rho_physA > 4.69` (`> 4x` normal rate);
       - Lowest recovery minimal variant (Fig. 6, Model 8: `I_{p,A}`, GHK, incl. `Cl-`):
         `14.3 / 5.25 > 2.72` (exceeding the `2x` metabolic ceiling of p. 13);
       - Detailed Kager et al. model (Fig. 7): `9.8 < 13 < 107` and `107 / 13 > 8.23` (`> 8x`).
    4. **Verbatim Erratum 3 (Fig. 2 caption 10x decimal error on lower bistability bound)**:
       `rhoLP1CaptionErr = 8.94006 = 10 * 0.894006 = 10 * rhoLP1`, and
       `rhoLP1 < rhoPhysA < rhoLP1CaptionErr < rhoHB3`, proving that the physiological pump rate
       `rho = 5.25 uA/cm^2` lies strictly inside the true bistable interval `(0.894006, 24.6269)`
       yet is falsely excluded by the caption's verbatim interval `[8.94006, 24.6269]`. -/
theorem solution_biophysical_witnesses_and_erratum3 :
    (ecsVolumeFraction witnessIonModelParams.omega_i witnessIonModelParams.omega_e = 1 / 4 ∧
      volumeRatio witnessIonModelParams.omega_i witnessIonModelParams.omega_e = 3 ∧
      (9555 : ℝ) / 1000000 < (922 : ℝ) / 96485 ∧
      (922 : ℝ) / 96485 < (9557 : ℝ) / 1000000 ∧
      capCoupling witnessIonModelParams < (5 : ℝ) / 100000) ∧
    (0 < witnessPublishedBifurcationStats.rhoLP1 ∧
      witnessPublishedBifurcationStats.rhoLP1 < witnessPublishedBifurcationStats.rhoHOM3 ∧
      witnessPublishedBifurcationStats.rhoHOM3 < witnessPublishedBifurcationStats.rhoPhysA ∧
      witnessPublishedBifurcationStats.rhoPhysA < witnessPublishedBifurcationStats.rhoHB3 ∧
      witnessPublishedBifurcationStats.rhoHB3 < witnessPublishedBifurcationStats.rhoHOM1 ∧
      witnessPublishedBifurcationStats.rhoHOM1 < witnessPublishedBifurcationStats.rhoHB1 ∧
      witnessPublishedBifurcationStats.rhoHB1 < witnessPublishedBifurcationStats.rhoHOM2 ∧
      witnessPublishedBifurcationStats.rhoHOM2 < witnessPublishedBifurcationStats.rhoHB2 ∧
      witnessPublishedBifurcationStats.rhoHB2 < witnessPublishedBifurcationStats.rhoLP2) ∧
    ((469 : ℝ) / 100 <
        witnessPublishedBifurcationStats.rhoHB3 / witnessPublishedBifurcationStats.rhoPhysA ∧
      (272 : ℝ) / 100 <
        witnessPublishedBifurcationStats.rhoModel8Recovery /
          witnessPublishedBifurcationStats.rhoPhysA ∧
      witnessPublishedBifurcationStats.rhoKagerLP < witnessPublishedBifurcationStats.rhoKagerPhys ∧
      witnessPublishedBifurcationStats.rhoKagerPhys <
        witnessPublishedBifurcationStats.rhoKagerRecovery ∧
      (823 : ℝ) / 100 <
        witnessPublishedBifurcationStats.rhoKagerRecovery /
          witnessPublishedBifurcationStats.rhoKagerPhys) ∧
    (witnessPublishedBifurcationStats.rhoLP1CaptionErr =
        10 * witnessPublishedBifurcationStats.rhoLP1 ∧
      witnessPublishedBifurcationStats.rhoLP1 < witnessPublishedBifurcationStats.rhoPhysA ∧
      witnessPublishedBifurcationStats.rhoPhysA <
        witnessPublishedBifurcationStats.rhoLP1CaptionErr ∧
      witnessPublishedBifurcationStats.rhoLP1CaptionErr <
        witnessPublishedBifurcationStats.rhoHB3 ∧
      ¬ (witnessPublishedBifurcationStats.rhoLP1CaptionErr ≤
          witnessPublishedBifurcationStats.rhoPhysA)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ecsVolumeFraction volumeRatio capCoupling witnessIonModelParams
    norm_num
  · unfold witnessPublishedBifurcationStats
    norm_num
  · unfold witnessPublishedBifurcationStats
    norm_num
  · unfold witnessPublishedBifurcationStats
    norm_num

end

end BioProblems.NeuronIonHomeostasisBistability
