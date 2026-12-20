import BioProblems.Statements.SpermatogonialStemStochasticFate

/-!
# Verified Proofs for Spermatogonial Stem Cell Stochastic Self-Renewal & Eq. (2) Erratum

Machine-checked Lean 4 proofs for Wu Z et al. (2009), *Journal of Cell Biology* 187(7):1009–1021
(`PMC2779229`):
1. `solution_discrete_geometric_sum_and_stem_ratio_invariance`
2. `solution_exact_clone_survival_law`
3. `solution_jcb_eq2_dimensional_and_boundary_erratum`
-/

namespace BioProblems.Proofs.SpermatogonialStemStochasticFate

open BioProblems.Statements.SpermatogonialStemStochasticFate

private lemma sum_transit_amplifying (k : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ∑ j ∈ Finset.range k, (1 - s) * (s⁻¹) ^ (j + 1) = (s⁻¹) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : (1 - s) * (s⁻¹) ^ (n + 1) = (s⁻¹) ^ (n + 1) - (s⁻¹) ^ n := by
      rw [pow_succ]
      have hmul : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
      calc
        (1 - s) * ((s⁻¹) ^ n * s⁻¹)
            = (s⁻¹) ^ n * s⁻¹ - (s⁻¹) ^ n * (s * s⁻¹) := by ring
        _ = (s⁻¹) ^ n * s⁻¹ - (s⁻¹) ^ n := by rw [hmul, mul_one]
    linarith

private lemma hasDerivAt_rpow_div {s c : ℝ} (hs : 0 < s) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ => s ^ (x / c)) ((Real.log s / c) * s ^ (t / c)) t := by
  have hfn : (fun x : ℝ => s ^ (x / c)) = fun x => Real.exp ((Real.log s / c) * x) := by
    funext x
    rw [Real.rpow_def_of_pos hs]
    congr 1
    ring
  rw [hfn]
  have hlin : HasDerivAt (fun x : ℝ => (Real.log s / c) * x) (Real.log s / c) t := by
    simpa using (hasDerivAt_id' t).const_mul (Real.log s / c)
  have hexp := hlin.exp
  have hval : Real.exp ((Real.log s / c) * t) * (Real.log s / c) =
      (Real.log s / c) * s ^ (t / c) := by
    rw [Real.rpow_def_of_pos hs]
    have harg : Real.log s * (t / c) = Real.log s / c * t := by ring
    rw [harg, mul_comm]
  have _ := hc
  exact hexp.congr_deriv hval

theorem solution_discrete_geometric_sum_and_stem_ratio_invariance :
    TargetDiscreteGeometricSumAndStemRatioInvariance := by
  refine ⟨?_, ?_⟩
  · intro q s hs _hs1
    exact sum_transit_amplifying (q + 1) (ne_of_gt hs)
  · intro S0 s q c t hS0 hs hs1 hq hc
    have hgt : totalGermCount S0 s q c t = (2 * s) ^ (t / c) * initialTotalGerm S0 s q := by
      unfold totalGermCount sscCount diffCount initialTotalGerm
      ring
    have h2s_pos : 0 < 2 * s := by linarith
    have hpow2s_pos : 0 < (2 * s) ^ (t / c) := Real.rpow_pos_of_pos h2s_pos _
    have hG0_pos : 0 < initialTotalGerm S0 s q := by
      unfold initialTotalGerm
      exact mul_pos hS0 (Real.rpow_pos_of_pos hs _)
    have hlog : Real.log (totalGermCount S0 s q c t) =
        (Real.log (2 * s) / c) * t + Real.log (initialTotalGerm S0 s q) := by
      rw [hgt, Real.log_mul (ne_of_gt hpow2s_pos) (ne_of_gt hG0_pos), Real.log_rpow h2s_pos]
      ring
    have hthresh : 0 < Real.log (2 * s) / c ↔ (1 : ℝ) / 2 < s := by
      rw [div_pos_iff_of_pos_right hc, Real.log_pos_iff (le_of_lt h2s_pos)]
      constructor <;> intro h <;> linarith
    have hratio : sscCount S0 s c t / totalGermCount S0 s q c t = s ^ (q + 1) := by
      rw [hgt]
      unfold sscCount initialTotalGerm
      have hpow_ne : (2 * s) ^ (t / c) ≠ 0 := ne_of_gt hpow2s_pos
      have hS0_ne : S0 ≠ 0 := ne_of_gt hS0
      have hs_ne : s ^ (-(q + 1)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
      calc
        (2 * s) ^ (t / c) * S0 / ((2 * s) ^ (t / c) * (S0 * s ^ (-(q + 1))))
            = (s ^ (-(q + 1)))⁻¹ := by field_simp [hpow_ne, hS0_ne, hs_ne]
        _ = s ^ (q + 1) := by
          rw [Real.rpow_neg (le_of_lt hs), inv_inv]
    have hRs_pos : 0 < s ^ (q + 1) := Real.rpow_pos_of_pos hs _
    have hRs_lt1 : s ^ (q + 1) < 1 := Real.rpow_lt_one (le_of_lt hs) hs1 (by linarith)
    exact ⟨hgt, hlog, hthresh, hratio, hRs_pos, hRs_lt1⟩

theorem solution_exact_clone_survival_law : TargetExactCloneSurvivalLaw := by
  refine ⟨?_, ?_⟩
  · intro q m S0 s hm hS0 hs _hs1
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hS0_ne : S0 ≠ 0 := ne_of_gt hS0
    have hsum :
        ∑ j ∈ Finset.range (q + 1 - m), S0 * (1 - s) * (s⁻¹) ^ (j + 1) =
        S0 * ((s⁻¹) ^ (q + 1 - m) - 1) := by
      have hrew :
          ∑ j ∈ Finset.range (q + 1 - m), S0 * (1 - s) * (s⁻¹) ^ (j + 1) =
          S0 * ∑ j ∈ Finset.range (q + 1 - m), (1 - s) * (s⁻¹) ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      rw [hrew, sum_transit_amplifying (q + 1 - m) hs_ne]
    rw [hsum]
    have hnum : S0 + S0 * ((s⁻¹) ^ (q + 1 - m) - 1) = S0 * (s⁻¹) ^ (q + 1 - m) := by ring
    rw [hnum]
    have hpow_split : (s⁻¹) ^ (q + 1) = (s⁻¹) ^ (q + 1 - m) * (s⁻¹) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hpow_split]
    have h1 : (s⁻¹) ^ (q + 1 - m) ≠ 0 := pow_ne_zero _ (inv_ne_zero hs_ne)
    have h2 : (s⁻¹) ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero hs_ne)
    calc
      S0 * (s⁻¹) ^ (q + 1 - m) / (S0 * ((s⁻¹) ^ (q + 1 - m) * (s⁻¹) ^ m))
          = ((s⁻¹) ^ m)⁻¹ := by field_simp [hS0_ne, h1, h2]
      _ = s ^ m := by rw [inv_pow, inv_inv]
  · intro s q c hs hs1 _hq hc
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hlog_neg : Real.log s < 0 := Real.log_neg hs hs1
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold exactAliveFrac
      simp
    · unfold exactAliveFrac
      have hdiv : (q + 1) * c / c = q + 1 := mul_div_cancel_right₀ (q + 1) hc_ne
      rw [hdiv]
    · intro t1 t2 hlt
      unfold exactAliveFrac
      rw [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos hs]
      apply Real.exp_lt_exp.mpr
      have hdiv_lt : t1 / c < t2 / c := div_lt_div_of_pos_right hlt hc
      nlinarith
    · intro t
      refine ⟨?_, div_neg_of_neg_of_pos hlog_neg hc⟩
      unfold exactAliveFrac
      exact hasDerivAt_rpow_div hs hc_ne t

theorem solution_jcb_eq2_dimensional_and_boundary_erratum :
    TargetJCBEquation2DimensionalAndBoundaryErratum := by
  refine ⟨?_, ?_, ?_⟩
  · intro S0 G0 s q c t _hS0 hG0 hs hs1 hc
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hG0_ne : G0 ≠ 0 := ne_of_gt hG0
    have hlog_ne : Real.log s ≠ 0 := ne_of_lt (Real.log_neg hs hs1)
    unfold paperEq2Alive
    have hbase := hasDerivAt_rpow_div hs hc_ne t
    have hmul := (hbase.const_mul
      (-(c * S0 * (1 - s) * s ^ (-(q + 1))) / (G0 * Real.log s))).add_const (S0 / G0)
    have hpow : s ^ (-(q + 1)) * s ^ (t / c) = s ^ (-(q + 1) + t / c) :=
      (Real.rpow_add hs (-(q + 1)) (t / c)).symm
    have hval :
        -(c * S0 * (1 - s) * s ^ (-(q + 1))) / (G0 * Real.log s) * (Real.log s / c * s ^ (t / c)) =
        -(S0 * (1 - s) * s ^ (-(q + 1) + t / c)) / G0 := by
      rw [← hpow]
      field_simp [hc_ne, hG0_ne, hlog_ne]
    exact hmul.congr_deriv hval
  · intro S0 s q c hS0 hs hs1 hc
    have hS0_ne : S0 ≠ 0 := ne_of_gt hS0
    have hlog_neg : Real.log s < 0 := Real.log_neg hs hs1
    have hlog_ne : Real.log s ≠ 0 := ne_of_lt hlog_neg
    have hpow_ne : s ^ (-(q + 1)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
    have hval0 : paperEq2Alive S0 (initialTotalGerm S0 s q) s q c 0 =
        -(c * (1 - s)) / Real.log s + s ^ (q + 1) := by
      unfold paperEq2Alive initialTotalGerm
      simp only [zero_div, Real.rpow_zero, mul_one]
      have hinv : S0 / (S0 * s ^ (-(q + 1))) = s ^ (q + 1) := by
        calc
          S0 / (S0 * s ^ (-(q + 1))) = (s ^ (-(q + 1)))⁻¹ := by field_simp [hS0_ne, hpow_ne]
          _ = s ^ (q + 1) := by rw [Real.rpow_neg (le_of_lt hs), inv_inv]
      rw [hinv]
      congr 1
      field_simp [hS0_ne, hpow_ne, hlog_ne]
    have hlog_lt : Real.log s < s - 1 := Real.log_lt_sub_one_of_pos hs (ne_of_lt hs1)
    have hfrac_pos : 0 < -(1 - s) / Real.log s :=
      div_pos_of_neg_of_neg (by linarith) hlog_neg
    have hfrac_lt1 : -(1 - s) / Real.log s < 1 := by
      rw [div_lt_one_of_neg hlog_neg]
      linarith
    refine ⟨hval0, hfrac_pos, hfrac_lt1, ?_⟩
    intro hc_gt
    rw [hval0]
    have h1ms : 0 < 1 - s := by linarith
    have hmul : -(1 - s ^ (q + 1)) * Real.log s < c * (1 - s) :=
      (div_lt_iff₀ h1ms).mp hc_gt
    have hstep : 1 - s ^ (q + 1) < -(c * (1 - s)) / Real.log s := by
      rw [lt_div_iff_of_neg hlog_neg]
      linarith
    linarith
  · dsimp only
    have hs_pos : (0 : ℝ) < 618 / 1000 := by norm_num
    have hs_lt1 : (618 : ℝ) / 1000 < 1 := by norm_num
    have hlog_neg : Real.log ((618 : ℝ) / 1000) < 0 := Real.log_neg hs_pos hs_lt1
    have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hsq_lt : ((1000 : ℝ) / 618) ^ 2 < Real.exp 1 := by linarith
    have hexp_half : (1000 : ℝ) / 618 < Real.exp (1 / 2) := by
      have hsq_exp : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      have hexp_nn : 0 ≤ Real.exp (1 / 2) := le_of_lt (Real.exp_pos _)
      nlinarith
    have hexp_neg_half : Real.exp (-(1 / 2 : ℝ)) < 618 / 1000 := by
      rw [Real.exp_neg]
      have h1 : (Real.exp (1 / 2))⁻¹ < ((1000 : ℝ) / 618)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hexp_half
      have h2 : ((1000 : ℝ) / 618)⁻¹ = (618 : ℝ) / 1000 := by norm_num
      linarith
    have hlog_gt : -(1 / 2 : ℝ) < Real.log ((618 : ℝ) / 1000) := by
      rw [← Real.log_exp (-(1 / 2 : ℝ))]
      exact Real.log_lt_log (Real.exp_pos _) hexp_neg_half
    have hneg_log_pos : 0 < -Real.log ((618 : ℝ) / 1000) := by linarith
    have hneg_log_lt : -Real.log ((618 : ℝ) / 1000) < 1 / 2 := by linarith
    have hdiv_gt :
        (167 : ℝ) / 100 * (1 - 618 / 1000) / (1 / 2) <
        -((167 : ℝ) / 100 * (1 - 618 / 1000)) / Real.log ((618 : ℝ) / 1000) := by
      have hrew : -((167 : ℝ) / 100 * (1 - 618 / 1000)) / Real.log ((618 : ℝ) / 1000) =
          ((167 : ℝ) / 100 * (1 - 618 / 1000)) / (-Real.log ((618 : ℝ) / 1000)) := by
        rw [div_neg, neg_div]
      rw [hrew]
      exact div_lt_div_of_pos_left (by norm_num) hneg_log_pos hneg_log_lt
    constructor <;> linarith

/- Wu et al., (1)–(3), Fig. 5, Materials and methods and Discussion, extrinsic input.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC2779229.1/PMC2779229.1.xml -/

theorem solution_fixed_points {s r x : ℝ} (hr : 0 < r) :
    Daughters s r x=x ↔ x=1 ∨ x=(1-2*s+r)/r := by
  have he : Daughters s r x-x=(x-1)*(x*r-(1-2*s+r)) := by unfold Daughters; ring
  rw [← sub_eq_zero,he,mul_eq_zero,sub_eq_zero,sub_eq_zero,eq_div_iff hr.ne']

theorem solution_same_marginal (x : ℝ) :
    Daughters (1/2) 0 x=x ∧ Daughters (1/2) (1/2) x-x=(x-1)^2/2 := by
  unfold Daughters
  constructor <;> ring

theorem solution_uniform_loss {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (p : ℕ → ℝ) (hp : p 0 ≤ 1) (hn : ∀ n, 0 ≤ p n)
    (hstep : ∀ n, p (n+1) ≤ q*p n) :
    (∀ n, p n ≤ q^n) ∧ Filter.Tendsto p Filter.atTop (nhds 0) := by
  have h (n : ℕ) : p n ≤ q^n := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [pow_succ']
      exact (hstep n).trans (mul_le_mul_of_nonneg_left ih hq)
  exact ⟨h, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1) hn h⟩

theorem solution_capacity {a : ℝ} {n K : ℕ} (ha : 0 ≤ a) (hu : a ≤ 1) (hn : n ≤ K) :
    a^K ≤ a^n := pow_le_pow_of_le_one ha hu hn

end BioProblems.Proofs.SpermatogonialStemStochasticFate
