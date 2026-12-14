import BioProblems.Statements.CriticalBrainTemporalCorrelations

/-!
# Verified Proofs: Critical Brain Dynamics, Baseline-Invariant TCs & ASM/SWS Perturbations

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.CriticalBrainTemporalCorrelations` for Müller et al. (2025),
*PNAS* 122(14):e2417117122 (`PMC12002245`).
-/

namespace BioProblems.Proofs.CriticalBrainTemporalCorrelations

open BioProblems.Statements.CriticalBrainTemporalCorrelations

private lemma gaussianKernel_hasDeriv (σ r : ℝ) (hσ : 0 < σ) :
    HasDerivAt (gaussianKernel σ) (-(r / σ ^ 2) * gaussianKernel σ r) r := by
  unfold gaussianKernel
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * σ ^ 2))
      (-(2 * r) / (2 * σ ^ 2)) r := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    simp only [Nat.reduceSub, pow_one] at hp
    exact (hp.neg).div_const (2 * σ ^ 2)
  have h2 := h1.exp
  have hEq : Real.exp (-(r ^ 2) / (2 * σ ^ 2)) * (-(2 * r) / (2 * σ ^ 2)) =
      -(r / σ ^ 2) * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) := by
    have hσne : σ ≠ 0 := ne_of_gt hσ
    field_simp [hσne]
  simpa only [hEq] using h2

private lemma clip01_lipschitz (x y : ℝ) : |clip01 x - clip01 y| ≤ |x - y| := by
  unfold clip01
  rw [abs_le]
  constructor
  · by_cases hx0 : x ≤ 0
    · by_cases hy0 : y ≤ 0
      · simp [max_eq_left (min_le_of_right_le hx0), max_eq_left (min_le_of_right_le hy0)]
      · push Not at hy0
        have hmx : max 0 (min 1 x) = 0 := max_eq_left (min_le_of_right_le hx0)
        rw [hmx, zero_sub]
        have hmy : max 0 (min 1 y) ≤ y := max_le (le_of_lt hy0) (min_le_right 1 y)
        have hxy : y - x ≤ |x - y| := by
          rw [abs_sub_comm]
          exact le_abs_self (y - x)
        linarith
    · push Not at hx0
      by_cases hx1 : x ≤ 1
      · have hmx : max 0 (min 1 x) = x := by
          rw [min_eq_right hx1, max_eq_right (le_of_lt hx0)]
        rw [hmx]
        have hmy : max 0 (min 1 y) ≤ max 0 y := max_le_max_left 0 (min_le_right 1 y)
        by_cases hy0 : y ≤ 0
        · have hmy0 : max 0 (min 1 y) = 0 := max_eq_left (min_le_of_right_le hy0)
          rw [hmy0]
          have : 0 ≤ |x - y| := abs_nonneg _
          linarith
        · push Not at hy0
          have hmy_le : max 0 (min 1 y) ≤ y := max_le (le_of_lt hy0) (min_le_right 1 y)
          have hxy : y - x ≤ |x - y| := by
            rw [abs_sub_comm]
            exact le_abs_self (y - x)
          linarith
      · push Not at hx1
        have hmx : max 0 (min 1 x) = 1 := by
          rw [min_eq_left (le_of_lt hx1)]
          norm_num
        rw [hmx]
        have hmy : max 0 (min 1 y) ≤ 1 := max_le (by norm_num) (min_le_left 1 y)
        have : 0 ≤ |x - y| := abs_nonneg _
        linarith
  · by_cases hy0 : y ≤ 0
    · have hmy : max 0 (min 1 y) = 0 := max_eq_left (min_le_of_right_le hy0)
      rw [hmy, sub_zero]
      by_cases hx0 : x ≤ 0
      · rw [max_eq_left (min_le_of_right_le hx0)]
        exact abs_nonneg _
      · push Not at hx0
        have hmx : max 0 (min 1 x) ≤ x := max_le (le_of_lt hx0) (min_le_right 1 x)
        have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
        linarith
    · push Not at hy0
      by_cases hy1 : y ≤ 1
      · have hmy : max 0 (min 1 y) = y := by
          rw [min_eq_right hy1, max_eq_right (le_of_lt hy0)]
        rw [hmy]
        by_cases hx0 : x ≤ 0
        · rw [max_eq_left (min_le_of_right_le hx0)]
          have : 0 ≤ |x - y| := abs_nonneg _
          linarith
        · push Not at hx0
          have hmx : max 0 (min 1 x) ≤ x := max_le (le_of_lt hx0) (min_le_right 1 x)
          have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
          linarith
      · push Not at hy1
        have hmy : max 0 (min 1 y) = 1 := by
          rw [min_eq_left (le_of_lt hy1)]
          norm_num
        rw [hmy]
        have hmx : max 0 (min 1 x) ≤ 1 := max_le (by norm_num) (min_le_left 1 x)
        have : 0 ≤ |x - y| := abs_nonneg _
        linarith

private lemma branchingStep_iterate_subcritical (lam m0 : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm0 : 0 ≤ m0) (hm1 : m0 ≤ 1) :
    ∀ t : ℕ, (branchingStep lam)^[t] m0 = lam ^ t * m0 := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold branchingStep clip01
    have hpow0 : 0 ≤ lam ^ k := pow_nonneg (le_of_lt hlam0) k
    have hpow1 : lam ^ k ≤ 1 := pow_le_one₀ (le_of_lt hlam0) (le_of_lt hlam1)
    have hprod0 : 0 ≤ lam * (lam ^ k * m0) := by positivity
    have hprod1 : lam * (lam ^ k * m0) ≤ 1 := by
      have hkm : lam ^ k * m0 ≤ 1 := by nlinarith
      nlinarith
    rw [min_eq_right hprod1, max_eq_right hprod0]
    ring

/-- Proof of Target 1: Gaussian coupling, clipped branching activation, and sharp phase
transition at `λ = 1`. -/
theorem solution_gaussian_kernel_and_clipped_branching :
    TargetGaussianKernelAndClippedBranching := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ r hσ
    refine ⟨?_, ?_, ?_, gaussianKernel_hasDeriv σ r hσ⟩
    · exact Real.exp_pos _
    · unfold gaussianKernel
      have harg : -(r ^ 2) / (2 * σ ^ 2) ≤ 0 := by
        have hnum : -(r ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg r)
        have hden : 0 < 2 * σ ^ 2 := by positivity
        exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
      exact Real.exp_le_one_iff.mpr harg
    · unfold gaussianKernel
      simp
  · intro σ r1 r2 hσ hr1 hr12
    unfold gaussianKernel
    apply Real.exp_lt_exp.mpr
    have hden : 0 < 2 * σ ^ 2 := by positivity
    have hsq : r1 ^ 2 < r2 ^ 2 := by nlinarith
    have hneg : -(r2 ^ 2) < -(r1 ^ 2) := by linarith
    exact div_lt_div_of_pos_right hneg hden
  · intro x y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, clip01_lipschitz x y⟩
    · exact le_max_left 0 _
    · exact max_le (by norm_num) (min_le_left 1 x)
    · intro hx; exact max_eq_left (min_le_of_right_le hx)
    · intro hx0 hx1
      unfold clip01
      rw [min_eq_right hx1, max_eq_right hx0]
    · intro hx1
      unfold clip01
      rw [min_eq_left hx1]
      norm_num
    · intro hxy
      exact max_le_max_left 0 (min_le_min_left 1 hxy)
  · intro lam hlam0 hlam1
    constructor
    · intro m hm0 hm1
      unfold branchingStep clip01
      have hprod0 : 0 ≤ lam * m := by positivity
      have hprod1 : lam * m ≤ 1 := by nlinarith
      rw [min_eq_right hprod1, max_eq_right hprod0]
      constructor
      · intro hfix
        have hmul : (1 - lam) * m = 0 := by linarith
        have hne : 1 - lam ≠ 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hne
      · intro hm; simp [hm]
    · intro m0 hm0 hm1
      have hiter := branchingStep_iterate_subcritical lam m0 hlam0 hlam1 hm0 hm1
      refine ⟨hiter, ?_⟩
      have hEq : (fun t : ℕ => (branchingStep lam)^[t] m0) = (fun t : ℕ => lam ^ t * m0) :=
        funext hiter
      rw [hEq]
      have htend : Filter.Tendsto (fun t : ℕ => lam ^ t) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hlam0) hlam1
      have hmul := htend.mul_const m0
      simpa using hmul
  · intro m hm0 hm1
    unfold branchingStep clip01
    rw [one_mul, min_eq_right hm1, max_eq_right hm0]
  · intro lam hlam1
    constructor
    · intro m hm0 hm1
      unfold branchingStep clip01
      constructor
      · intro hfix
        by_cases hlm : lam * m ≤ 1
        · rw [min_eq_right hlm, max_eq_right (by positivity : 0 ≤ lam * m)] at hfix
          have : (lam - 1) * m = 0 := by linarith
          nlinarith
        · push Not at hlm
          rw [min_eq_left (le_of_lt hlm)] at hfix
          have : max (0 : ℝ) 1 = 1 := by norm_num
          linarith
      · intro hm
        rw [hm, mul_one, min_eq_left (le_of_lt hlam1)]
        norm_num
    · intro m0 hm0 _hm1
      have htend : Filter.Tendsto (fun n : ℕ => lam ^ n) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hlam1
      have harch := (Filter.tendsto_atTop.mp htend (1 / m0)).exists
      rcases harch with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hN (le_of_lt hm0)
      have h1 : (1 / m0) * m0 = 1 := one_div_mul_cancel (ne_of_gt hm0)
      linarith

private lemma tcLag1_hasDeriv (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    HasDerivAt tcLag1 (Real.log 2 / (lam * (Real.log lam) ^ 2)) lam := by
  unfold tcLag1
  have hlog_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  have hlog_ne : Real.log lam ≠ 0 := ne_of_lt hlog_neg
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
  have hlog : HasDerivAt Real.log lam⁻¹ lam := Real.hasDerivAt_log hlam_ne
  have hinv : HasDerivAt (fun x => (Real.log x)⁻¹) (-(lam⁻¹) / (Real.log lam) ^ 2) lam :=
    hlog.inv hlog_ne
  have hquot : HasDerivAt (fun x => Real.log 2 / Real.log x)
      (Real.log 2 * (-(lam⁻¹) / (Real.log lam) ^ 2)) lam := by
    have hc := hinv.const_mul (Real.log 2)
    simpa [div_eq_mul_inv] using hc
  have hsub : HasDerivAt (fun x => (1 : ℝ) - Real.log 2 / Real.log x)
      (0 - Real.log 2 * (-(lam⁻¹) / (Real.log lam) ^ 2)) lam :=
    (hasDerivAt_const lam (1 : ℝ)).sub hquot
  have hEq : 0 - Real.log 2 * (-(lam⁻¹) / (Real.log lam) ^ 2) =
      Real.log 2 / (lam * (Real.log lam) ^ 2) := by
    field_simp [hlam_ne, hlog_ne]
    ring
  convert hsub using 1
  exact hEq.symm

private lemma tcLag1_strictMono (lam1 lam2 : ℝ)
    (h1 : 0 < lam1) (h12 : lam1 < lam2) (h2 : lam2 < 1) :
    tcLag1 lam1 < tcLag1 lam2 := by
  unfold tcLag1
  have hl1_neg : Real.log lam1 < 0 := Real.log_neg h1 (lt_trans h12 h2)
  have hl2_neg : Real.log lam2 < 0 := Real.log_neg (lt_trans h1 h12) h2
  have hlog_lt : Real.log lam1 < Real.log lam2 := Real.log_lt_log h1 h12
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos1 : 0 < -Real.log lam1 := neg_pos.mpr hl1_neg
  have hpos2 : 0 < -Real.log lam2 := neg_pos.mpr hl2_neg
  have hneg_lt : -Real.log lam2 < -Real.log lam1 := by linarith
  have hdiv : Real.log 2 / (-Real.log lam1) < Real.log 2 / (-Real.log lam2) :=
    div_lt_div_of_pos_left hlog2_pos hpos2 hneg_lt
  have hEq1 : 1 - Real.log 2 / Real.log lam1 = 1 + Real.log 2 / (-Real.log lam1) := by
    rw [div_neg]; ring
  have hEq2 : 1 - Real.log 2 / Real.log lam2 = 1 + Real.log 2 / (-Real.log lam2) := by
    rw [div_neg]; ring
  linarith

/-- Proof of Target 2: Exact baseline-invariant lag-1 TC formula, derivative, monotonicity,
and critical divergence to `+∞` as `λ → 1⁻`. -/
theorem solution_temporal_correlation_baseline_invariance_and_divergence :
    TargetTemporalCorrelationBaselineInvarianceAndDivergence := by
  refine ⟨?_, tcLag1_hasDeriv, tcLag1_strictMono, ?_⟩
  · intro b lam _hb0 _hb1 hlam0 hlam1
    have hlog_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
    have hlog_ne : Real.log lam ≠ 0 := ne_of_lt hlog_neg
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · unfold autocorr tcLag1
      change (1 - b) * lam ^ (1 - Real.log 2 / Real.log lam) + b =
        b + ((1 - b) * lam ^ (1 : ℝ) + b - b) / 2
      rw [Real.rpow_one]
      rw [Real.rpow_def_of_pos hlam0]
      have hexp : Real.log lam * (1 - Real.log 2 / Real.log lam) = Real.log lam - Real.log 2 := by
        field_simp [hlog_ne]
      rw [hexp, Real.exp_sub, Real.exp_log hlam0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    · unfold tcLag1 tcLag0
      ring
    · unfold tcLag1
      have hdiv_neg : Real.log 2 / Real.log lam < 0 := div_neg_of_pos_of_neg hlog2_pos hlog_neg
      linarith
  · -- Critical divergence: `tcLag1 λ → +∞` as `λ → 1⁻`
    rw [Filter.tendsto_atTop]
    intro M
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set K : ℝ := max 1 (M - 1) with hK_def
    have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 1 (M - 1))
    set lam0 : ℝ := Real.exp (-(Real.log 2 / K)) with hlam0_def
    have hlam0_pos : 0 < lam0 := Real.exp_pos _
    have hlam0_lt1 : lam0 < 1 := by
      rw [hlam0_def, Real.exp_lt_one_iff]
      have : 0 < Real.log 2 / K := div_pos hlog2_pos hK_pos
      linarith
    have hmem : Set.Ioo lam0 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
      have h1 : Set.Ioi lam0 ∈ nhds (1 : ℝ) := Ioi_mem_nhds hlam0_lt1
      have h2 : Set.Iio (1 : ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := self_mem_nhdsWithin
      have h3 : Set.Ioi lam0 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := nhdsWithin_le_nhds h1
      have hinter : Set.Ioi lam0 ∩ Set.Iio (1 : ℝ) = Set.Ioo lam0 1 := by
        ext x; simp [Set.mem_Ioo]
      rw [← hinter]
      exact Filter.inter_mem h3 h2
    filter_upwards [hmem] with lam hlam
    rcases hlam with ⟨hl_gt, hl_lt⟩
    have hl_pos : 0 < lam := lt_trans hlam0_pos hl_gt
    have hlog_neg : Real.log lam < 0 := Real.log_neg hl_pos hl_lt
    have hlog_gt : -(Real.log 2 / K) < Real.log lam := by
      have := Real.log_lt_log hlam0_pos hl_gt
      rwa [hlam0_def, Real.log_exp] at this
    have hneg_lt : -Real.log lam < Real.log 2 / K := by linarith
    have hneg_pos : 0 < -Real.log lam := neg_pos.mpr hlog_neg
    have hK_le : K ≤ Real.log 2 / (-Real.log lam) := by
      rw [le_div_iff₀ hneg_pos]
      have hmul := (lt_div_iff₀ hK_pos).mp hneg_lt
      linarith
    have hM_le : M - 1 ≤ K := le_max_right 1 (M - 1)
    unfold tcLag1
    have hEq : 1 - Real.log 2 / Real.log lam = 1 + Real.log 2 / (-Real.log lam) := by
      rw [div_neg]; ring
    linarith

/-- Proof of Target 3: Unified TC shortening under ASM excitatory scaling (`f_exc`),
SWS off-periods (`p_Off`), and their combined action. -/
theorem solution_perturbation_disruption_asm_and_sws :
    TargetPerturbationDisruptionASMAndSWS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lamE lamI f1 f2 hE _hI hcrit hpos1 hf12 hf21
    have hlt12 : lambdaASM lamE lamI f1 < lambdaASM lamE lamI f2 := by
      unfold lambdaASM; nlinarith
    have hlt21 : lambdaASM lamE lamI f2 < 1 := by
      unfold lambdaASM; nlinarith
    exact ⟨hlt12, hlt21, tcLag1_strictMono _ _ hpos1 hlt12 hlt21⟩
  · intro lam pOff hlam0 hlam1 hp0 hp1
    have hpos : 0 < lambdaSWS lam pOff := by
      unfold lambdaSWS; nlinarith
    have hlt : lambdaSWS lam pOff < lam := by
      unfold lambdaSWS; nlinarith
    exact ⟨hpos, hlt, tcLag1_strictMono _ _ hpos hlt hlam1⟩
  · intro lam p1 p2 hlam0 hlam1 _hp10 hp12 hp21
    have hpos2 : 0 < lambdaSWS lam p2 := by
      unfold lambdaSWS; nlinarith
    have hlt : lambdaSWS lam p2 < lambdaSWS lam p1 := by
      unfold lambdaSWS; nlinarith
    have hlt1 : lambdaSWS lam p1 < 1 := by
      unfold lambdaSWS; nlinarith
    exact tcLag1_strictMono _ _ hpos2 hlt hlt1
  · intro lamE lamI fExc pOff hE _hI hcrit hposASM hf1 hp0 hp1
    have hASM_lt1 : lambdaASM lamE lamI fExc < 1 := by
      unfold lambdaASM; nlinarith
    have hSWS_lt1 : lambdaSWS 1 pOff < 1 := by
      unfold lambdaSWS; nlinarith
    have hcomb_pos : 0 < lambdaSWS (lambdaASM lamE lamI fExc) pOff := by
      unfold lambdaSWS; nlinarith
    have hcomb_lt_ASM : lambdaSWS (lambdaASM lamE lamI fExc) pOff < lambdaASM lamE lamI fExc := by
      unfold lambdaSWS; nlinarith
    have hcomb_lt_SWS : lambdaSWS (lambdaASM lamE lamI fExc) pOff < lambdaSWS 1 pOff := by
      unfold lambdaSWS; nlinarith
    exact ⟨hcomb_pos, hcomb_lt_ASM, hcomb_lt_SWS,
      tcLag1_strictMono _ _ hcomb_pos hcomb_lt_ASM hASM_lt1,
      tcLag1_strictMono _ _ hcomb_pos hcomb_lt_SWS hSWS_lt1⟩

end BioProblems.Proofs.CriticalBrainTemporalCorrelations
