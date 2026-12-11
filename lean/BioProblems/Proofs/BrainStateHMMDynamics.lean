import BioProblems.Statements.BrainStateHMMDynamics

/-!
# Verified Proofs for Brain State Hidden Markov Model (HMM) Dynamics

Machine-checked Lean 4 proofs for van der Meer JN, Breakspear M, Chang LJ, Sonkusare S &
Cocchi L (2020), *Nature Communications* 11:5004 (`PMC7536385`):
1. Row-stochastic transition matrix simplex invariance, power closure & `L¹` contraction
   (`solution_simplex_invariance`).
2. Exact geometric dwell-time infinite-series mean `E[D_i] = 1 / (1 - P_{ii})`,
   variance `Var(D_i) = P_{ii} / (1 - P_{ii})^2`, derivatives & monotonicity
   (`solution_geometric_dwell_time_moments`).
3. Fractional occupancy / switching-rate conservation `SR = 1 - ∑_i π_i P_{ii} = ∑_i π_i / E[D_i]`,
   Cauchy–Schwarz turnaround bound, stationary flow balance & 2-state bistable equilibrium
   (`solution_fractional_occupancy_switching_conservation`).
-/

namespace BioProblems.Proofs.BrainStateHMMDynamics

open BioProblems.Statements.BrainStateHMMDynamics

private lemma hmmStep_isProbDist {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsRowStochastic P) (hp : IsProbDist p) : IsProbDist (hmmStep P p) := by
  constructor
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (hP.1 i j))
  · unfold hmmStep
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP.2, mul_one]
    exact hp.2

private lemma rowStochastic_mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochastic P) (hQ : IsRowStochastic Q) : IsRowStochastic (P * Q) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j))
  · intro i
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2, mul_one]
    exact hP.2 i

private lemma rowStochastic_pow {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochastic P) (k : ℕ) : IsRowStochastic (P ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · intro i
      simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    exact rowStochastic_mul ih hP

theorem solution_simplex_invariance : TargetSimplexInvariance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n P hP i j
    have hle : P i j ≤ ∑ k : Fin n, P i k :=
      Finset.single_le_sum (fun k _ => hP.1 i k) (Finset.mem_univ j)
    linarith [hP.2 i]
  · intro n P p hP hp
    exact hmmStep_isProbDist hP hp
  · intro n P Q hP hQ
    exact rowStochastic_mul hP hQ
  · intro n P k hP
    exact rowStochastic_pow hP k
  · intro n P p k hP hp
    refine ⟨hmmStep_isProbDist (rowStochastic_pow hP k) hp, ?_⟩
    funext j
    unfold hmmStep
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · intro n P p q hP
    have hrewrite : ∀ j : Fin n,
        hmmStep P p j - hmmStep P q j = ∑ i : Fin n, (p i - q i) * P i j := by
      intro j
      unfold hmmStep
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    calc ∑ j : Fin n, |hmmStep P p j - hmmStep P q j|
        = ∑ j : Fin n, |∑ i : Fin n, (p i - q i) * P i j| := by
            simp_rw [hrewrite]
      _ ≤ ∑ j : Fin n, ∑ i : Fin n, |(p i - q i) * P i j| := by
            refine Finset.sum_le_sum ?_
            intro j _
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, ∑ i : Fin n, |p i - q i| * P i j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [abs_mul, abs_of_nonneg (hP.1 i j)]
      _ = ∑ i : Fin n, ∑ j : Fin n, |p i - q i| * P i j := Finset.sum_comm
      _ = ∑ i : Fin n, |p i - q i| * ∑ j : Fin n, P i j := by
            simp_rw [← Finset.mul_sum]
      _ = ∑ i : Fin n, |p i - q i| := by
            simp_rw [hP.2, mul_one]

private lemma dwell_partial_sum0 (r : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, dwellPMF r m = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dwellPMF
    ring

private lemma dwell_partial_sum1 (r : ℝ) (hr : 1 - r ≠ 0) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * dwellPMF r m =
      1 / (1 - r) - (1 / (1 - r)) * r ^ N - (N : ℝ) * r ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dwellPMF
    push_cast
    field_simp [hr]
    ring

private lemma dwell_partial_sum2 (r : ℝ) (hr : 1 - r ≠ 0) (N : ℕ) :
    ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 2) * dwellPMF r m =
      (1 + r) / (1 - r) ^ 2 - ((1 + r) / (1 - r) ^ 2) * r ^ N -
        (2 / (1 - r)) * ((N : ℝ) * r ^ N) - ((N : ℝ) ^ 2 * r ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dwellPMF
    push_cast
    field_simp [hr]
    ring

theorem solution_geometric_dwell_time_moments : TargetGeometricDwellTimeMoments := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr0 hr1
    have h1r_pos : 0 < 1 - r := by linarith
    have h1r_ne : 1 - r ≠ 0 := ne_of_gt h1r_pos
    have hpmf_nonneg : ∀ m : ℕ, 0 ≤ dwellPMF r m := fun m =>
      mul_nonneg (le_of_lt h1r_pos) (pow_nonneg hr0 m)
    have ht0 : Filter.Tendsto (fun N : ℕ => r ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have ht1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
    have ht2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
    have hSum0 : HasSum (fun m : ℕ => dwellPMF r m) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg hpmf_nonneg]
      simp_rw [dwell_partial_sum0]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht0
    have hSum1 : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * dwellPMF r m) (dwellMean r) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => mul_nonneg (Nat.cast_nonneg _) (hpmf_nonneg m))]
      simp_rw [dwell_partial_sum1 r h1r_ne]
      unfold dwellMean
      have hlim : Filter.Tendsto
          (fun N : ℕ => 1 / (1 - r) - (1 / (1 - r)) * r ^ N - (N : ℝ) * r ^ N)
          Filter.atTop (nhds (1 / (1 - r) - (1 / (1 - r)) * 0 - 0)) :=
        ((tendsto_const_nhds.sub (ht0.const_mul (1 / (1 - r)))).sub ht1)
      simpa using hlim
    have hSum2 : HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2) * dwellPMF r m)
        ((1 + r) / (1 - r) ^ 2) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg
        (fun m => mul_nonneg (sq_nonneg _) (hpmf_nonneg m))]
      simp_rw [dwell_partial_sum2 r h1r_ne]
      have hlim : Filter.Tendsto
          (fun N : ℕ =>
            (1 + r) / (1 - r) ^ 2 - ((1 + r) / (1 - r) ^ 2) * r ^ N -
              (2 / (1 - r)) * ((N : ℝ) * r ^ N) - ((N : ℝ) ^ 2 * r ^ N))
          Filter.atTop
          (nhds ((1 + r) / (1 - r) ^ 2 - ((1 + r) / (1 - r) ^ 2) * 0 -
            (2 / (1 - r)) * 0 - 0)) :=
        (((tendsto_const_nhds.sub (ht0.const_mul ((1 + r) / (1 - r) ^ 2))).sub
          (ht1.const_mul (2 / (1 - r)))).sub ht2)
      simpa using hlim
    have hSumVar : HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - dwellMean r) ^ 2 * dwellPMF r m)
        (dwellVar r) := by
      have hcomb := (hSum2.sub (hSum1.mul_left (2 * dwellMean r))).add
        (hSum0.mul_left (dwellMean r ^ 2))
      have hfun : (fun m : ℕ =>
            (((m + 1 : ℕ) : ℝ) ^ 2) * dwellPMF r m -
              (2 * dwellMean r) * (((m + 1 : ℕ) : ℝ) * dwellPMF r m) +
              (dwellMean r ^ 2) * dwellPMF r m) =
          (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - dwellMean r) ^ 2 * dwellPMF r m) := by
        funext m
        ring
      have hval : (1 + r) / (1 - r) ^ 2 - 2 * dwellMean r * dwellMean r + dwellMean r ^ 2 * 1 =
          dwellVar r := by
        unfold dwellMean dwellVar
        field_simp [h1r_ne]
        ring
      rw [hfun, hval] at hcomb
      exact hcomb
    exact ⟨hSum0, hSum1, hSum2, hSumVar⟩
  · intro r hr0 hr1
    have h1r_pos : 0 < 1 - r := by linarith
    have h1r_ne : 1 - r ≠ 0 := ne_of_gt h1r_pos
    have hsq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dwellMean
      rw [le_div_iff₀ h1r_pos]
      linarith
    · unfold dwellVar
      exact div_nonneg hr0 (le_of_lt hsq_pos)
    · unfold dwellMean
      rw [div_eq_iff h1r_ne]
      constructor <;> intro h <;> linarith
    · unfold dwellVar
      rw [div_eq_zero_iff]
      constructor
      · intro h
        rcases h with hr | hden
        · exact hr
        · linarith
      · intro hr
        exact Or.inl hr
  · intro r hr1
    have h1r_ne : 1 - r ≠ 0 := by linarith
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
      (hasDerivAt_id' r).const_sub (1 : ℝ)
    constructor
    · have hdiv := (hasDerivAt_const r (1 : ℝ)).div hsub h1r_ne
      have hfn : ((fun _ : ℝ => (1 : ℝ)) / fun u : ℝ => 1 - u) = dwellMean := by
        funext u; rfl
      have hval : ((0 : ℝ) * (1 - r) - 1 * -1) / (1 - r) ^ 2 = 1 / (1 - r) ^ 2 := by ring
      rw [hfn, hval] at hdiv
      exact hdiv
    · have hsq : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (2 * (1 - r) ^ (2 - 1) * (-1)) r :=
        hsub.pow 2
      have hdiv := (hasDerivAt_id' r).div hsq (pow_ne_zero 2 h1r_ne)
      have hfn : ((fun u : ℝ => u) / fun u : ℝ => (1 - u) ^ 2) = dwellVar := by
        funext u; rfl
      have hval : (1 * (1 - r) ^ 2 - r * (2 * (1 - r) ^ (2 - 1) * -1)) / ((1 - r) ^ 2) ^ 2 =
          (1 + r) / (1 - r) ^ 3 := by
        field_simp [h1r_ne]
        ring
      rw [hfn, hval] at hdiv
      exact hdiv
  · intro r1 r2 hr1 hr12 hr2
    have h1 : 0 < 1 - r1 := by linarith
    have h2 : 0 < 1 - r2 := by linarith
    constructor
    · unfold dwellMean
      exact one_div_lt_one_div_of_lt h2 (by linarith)
    · unfold dwellVar
      have hdiff : r2 / (1 - r2) ^ 2 - r1 / (1 - r1) ^ 2 =
          (r2 - r1) * (1 - r1 * r2) / ((1 - r2) ^ 2 * (1 - r1) ^ 2) := by
        have h1ne : 1 - r1 ≠ 0 := ne_of_gt h1
        have h2ne : 1 - r2 ≠ 0 := ne_of_gt h2
        field_simp [h1ne, h2ne]
        ring
      have hprod_lt : r1 * r2 < 1 := by nlinarith
      have hnum_pos : 0 < (r2 - r1) * (1 - r1 * r2) := mul_pos (by linarith) (by linarith)
      have hden_pos : 0 < (1 - r2) ^ 2 * (1 - r1) ^ 2 :=
        mul_pos (sq_pos_of_pos h2) (sq_pos_of_pos h1)
      have hpos : 0 < r2 / (1 - r2) ^ 2 - r1 / (1 - r1) ^ 2 := by
        rw [hdiff]
        exact div_pos hnum_pos hden_pos
      linarith
  · intro tr r htr hr0 hr1
    have h1r_pos : 0 < 1 - r := by linarith
    have hm_ge : 1 ≤ dwellMean r := by
      unfold dwellMean
      rw [le_div_iff₀ h1r_pos]
      linarith
    constructor
    · unfold dwellMeanSeconds
      nlinarith
    · intro r2 hr12 hr2
      unfold dwellMeanSeconds dwellMean
      have hlt : 1 / (1 - r) < 1 / (1 - r2) :=
        one_div_lt_one_div_of_lt (by linarith) (by linarith)
      exact mul_lt_mul_of_pos_left hlt htr

private lemma switchingRate_eq_one_sub_diag {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {pi : Fin n → ℝ}
    (hP : IsRowStochastic P) (hpi : IsProbDist pi) :
    switchingRate P pi = 1 - ∑ i : Fin n, pi i * P i i := by
  unfold switchingRate
  have hrow : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, pi i * P i j = pi i - pi i * P i i := by
    intro i
    rw [← Finset.mul_sum]
    have herase : ∑ j ∈ Finset.univ.erase i, P i j = 1 - P i i := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j => P i j) (Finset.mem_univ i)
      linarith [hP.2 i]
    rw [herase]
    ring
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, hpi.2]

theorem solution_fractional_occupancy_switching_conservation :
    TargetFractionalOccupancySwitchingConservation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n P pi hP hpi
    have hsr := switchingRate_eq_one_sub_diag hP hpi
    refine ⟨hsr, ?_, ?_⟩
    · unfold switchingRate
      exact Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => mul_nonneg (hpi.1 i) (hP.1 i j)))
    · have hdiag : 0 ≤ ∑ i : Fin n, pi i * P i i :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hpi.1 i) (hP.1 i i))
      linarith
  · intro n P pi hP hpi hdiag
    have hsr := switchingRate_eq_one_sub_diag hP hpi
    have hflux : switchingRate P pi = ∑ i : Fin n, pi i / dwellMean (P i i) := by
      rw [hsr]
      have hterm : ∀ i : Fin n, pi i / dwellMean (P i i) = pi i - pi i * P i i := by
        intro i
        unfold dwellMean
        have hne : 1 - P i i ≠ 0 := by linarith [hdiag i]
        field_simp [hne]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hpi.2]
    refine ⟨hflux, ?_, ?_, ?_⟩
    · rw [hflux]
      let u : Fin n → ℝ := fun i => Real.sqrt (pi i * dwellMean (P i i))
      let v : Fin n → ℝ := fun i => Real.sqrt (pi i / dwellMean (P i i))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have hdm_pos : ∀ i : Fin n, 0 < dwellMean (P i i) := fun i =>
        div_pos zero_lt_one (by linarith [hdiag i])
      have huv : ∑ i : Fin n, u i * v i = 1 := by
        have hterm : ∀ i : Fin n, u i * v i = pi i := by
          intro i
          dsimp only [u, v]
          rw [← Real.sqrt_mul (mul_nonneg (hpi.1 i) (le_of_lt (hdm_pos i)))]
          have hmul : (pi i * dwellMean (P i i)) * (pi i / dwellMean (P i i)) = pi i ^ 2 := by
            have hne : dwellMean (P i i) ≠ 0 := ne_of_gt (hdm_pos i)
            field_simp [hne]
          rw [hmul, Real.sqrt_sq (hpi.1 i)]
        simp_rw [hterm]
        exact hpi.2
      have hu2 : ∑ i : Fin n, u i ^ 2 = ∑ i : Fin n, pi i * dwellMean (P i i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Real.sq_sqrt (mul_nonneg (hpi.1 i) (le_of_lt (hdm_pos i)))
      have hv2 : ∑ i : Fin n, v i ^ 2 = ∑ i : Fin n, pi i / dwellMean (P i i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Real.sq_sqrt (div_nonneg (hpi.1 i) (le_of_lt (hdm_pos i)))
      rw [huv, hu2, hv2] at hcs
      norm_num at hcs
      exact hcs
    · intro dMin hdMin hle
      rw [hflux]
      calc ∑ i : Fin n, pi i / dwellMean (P i i)
          ≤ ∑ i : Fin n, pi i / dMin := by
              refine Finset.sum_le_sum ?_
              intro i _
              exact div_le_div_of_nonneg_left (hpi.1 i) hdMin (hle i)
        _ = (∑ i : Fin n, pi i) / dMin := by rw [← Finset.sum_div]
        _ = 1 / dMin := by rw [hpi.2]
    · intro dMax _hdMax hle
      rw [hflux]
      calc 1 / dMax
          = (∑ i : Fin n, pi i) / dMax := by rw [hpi.2]
        _ = ∑ i : Fin n, pi i / dMax := by rw [Finset.sum_div]
        _ ≤ ∑ i : Fin n, pi i / dwellMean (P i i) := by
              refine Finset.sum_le_sum ?_
              intro i _
              have hpos : 0 < dwellMean (P i i) := div_pos zero_lt_one (by linarith [hdiag i])
              exact div_le_div_of_nonneg_left (hpi.1 i) hpos (hle i)
  · intro n P pi hP hstat i
    have hout : ∑ j ∈ Finset.univ.erase i, pi i * P i j = pi i - pi i * P i i := by
      rw [← Finset.mul_sum]
      have herase : ∑ j ∈ Finset.univ.erase i, P i j = 1 - P i i := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j => P i j) (Finset.mem_univ i)
        linarith [hP.2 i]
      rw [herase]
      ring
    have hin : ∑ j ∈ Finset.univ.erase i, pi j * P j i = pi i - pi i * P i i := by
      have hstep : ∑ j : Fin n, pi j * P j i = pi i := congr_fun hstat.2 i
      have hadd := Finset.add_sum_erase Finset.univ (fun j => pi j * P j i) (Finset.mem_univ i)
      linarith
    linarith
  · intro p q hp0 hp1 hq0 hq1
    have hpq : 0 < p + q := by linarith
    have hpq_ne : p + q ≠ 0 := ne_of_gt hpq
    have hP : IsRowStochastic (bistableMatrix p q) := by
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [bistableMatrix] <;> linarith
      · intro i
        fin_cases i <;> simp [bistableMatrix, Fin.sum_univ_two]
    have hstat : IsStationary (bistableMatrix p q) (bistableStationary p q) := by
      constructor
      · constructor
        · intro i
          fin_cases i
          · simp only [bistableStationary]
            exact div_nonneg (le_of_lt hq0) (le_of_lt hpq)
          · simp only [bistableStationary]
            exact div_nonneg (le_of_lt hp0) (le_of_lt hpq)
        · simp [bistableStationary, Fin.sum_univ_two]
          field_simp [hpq_ne]
          ring
      · funext j
        fin_cases j <;>
          simp [hmmStep, bistableMatrix, bistableStationary, Fin.sum_univ_two] <;>
          field_simp [hpq_ne] <;>
          ring
    have hsr : switchingRate (bistableMatrix p q) (bistableStationary p q) =
        2 * p * q / (p + q) := by
      rw [switchingRate_eq_one_sub_diag hP hstat.1]
      simp [bistableMatrix, bistableStationary, Fin.sum_univ_two]
      field_simp [hpq_ne]
      ring
    refine ⟨hP, hstat, hsr, ?_⟩
    rw [hsr]
    unfold dwellMean
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have hq_ne : q ≠ 0 := ne_of_gt hq0
    have h1p : 1 - (1 - p) = p := by ring
    have h1q : 1 - (1 - q) = q := by ring
    rw [h1p, h1q]
    field_simp [hp_ne, hq_ne, hpq_ne]
    ring

end BioProblems.Proofs.BrainStateHMMDynamics
