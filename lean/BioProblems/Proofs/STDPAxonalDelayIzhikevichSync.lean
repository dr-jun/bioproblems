import BioProblems.Statements.STDPAxonalDelayIzhikevichSync

/-!
# Formal Proofs for STDP with Axonal Delay in Izhikevich Neuronal Networks

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering Izhikevich nullclines, saddle-node and Andronov-Hopf bifurcations, bi-exponential
synaptic conductance kernel positivity, peak time, global maximum, and unit integral,
temporally shifted soft-bound STDP invariance, sign crossover, reciprocal symmetry, and
delay-independent balanced-drift fixed point, Kuramoto `R^2` bounds, `U(1)` phase-shift
invariance, exact `S(t)`-`R^2` algebraic bridge, avalanche scaling, branching-ratio
stationarity, and 5 verbatim published errata audited directly against `arXiv:1907.09270`
(`Paper_STDP.tex`) for Khoshkhou and Montakhab (2019, *Frontiers in Systems Neuroscience* 13:73).
-/

namespace BioProblems.STDPAxonalDelayIzhikevichSync

noncomputable section

open Finset

/-! ### Private Algebraic Helpers -/

private lemma cos_half_sub_sq (x y : ℝ) :
    (Real.cos ((x - y) / 2)) ^ 2 = (1 + Real.cos (x - y)) / 2 := by
  have h2 : Real.cos (x - y) = 2 * (Real.cos ((x - y) / 2)) ^ 2 - 1 := by
    have hmul : x - y = 2 * ((x - y) / 2) := by ring
    conv_lhs => rw [hmul]
    exact Real.cos_two_mul ((x - y) / 2)
  linarith

private lemma sum_cos_sub_eq_sq_add_sq {N : ℕ} (phi : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, Real.cos (phi i - phi j) =
      (∑ i : Fin N, Real.cos (phi i)) ^ 2 + (∑ i : Fin N, Real.sin (phi i)) ^ 2 := by
  have hsplit :
      ∑ i : Fin N, ∑ j : Fin N, Real.cos (phi i - phi j) =
        ∑ i : Fin N, ∑ j : Fin N,
          (Real.cos (phi i) * Real.cos (phi j) + Real.sin (phi i) * Real.sin (phi j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Real.cos_sub (phi i) (phi j)
  rw [hsplit]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]

private lemma sum_cos_half_sq_all {N : ℕ} (phi : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (Real.cos ((phi i - phi j) / 2)) ^ 2 =
      ((N : ℝ) ^ 2 + ((∑ i : Fin N, Real.cos (phi i)) ^ 2 +
        (∑ i : Fin N, Real.sin (phi i)) ^ 2)) / 2 := by
  have h1 :
      ∑ i : Fin N, ∑ j : Fin N, (Real.cos ((phi i - phi j) / 2)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ((1 : ℝ) + Real.cos (phi i - phi j)) / 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact cos_half_sub_sq (phi i) (phi j)
  rw [h1]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_cos_sub_eq_sq_add_sq]
  ring

private lemma sum_offdiag_cos_half_sq {N : ℕ} (phi : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (Real.cos ((phi i - phi j) / 2)) ^ 2 =
      (∑ i : Fin N, ∑ j : Fin N, (Real.cos ((phi i - phi j) / 2)) ^ 2) - (N : ℝ) := by
  have hrow : ∀ i : Fin N,
      (1 : ℝ) + ∑ j ∈ Finset.univ.erase i, (Real.cos ((phi i - phi j) / 2)) ^ 2 =
        ∑ j : Fin N, (Real.cos ((phi i - phi j) / 2)) ^ 2 := by
    intro i
    have h := Finset.add_sum_erase Finset.univ
      (fun j : Fin N => (Real.cos ((phi i - phi j) / 2)) ^ 2) (Finset.mem_univ i)
    simp only [sub_self, zero_div, Real.cos_zero, one_pow] at h
    exact h
  have hsum :
      ∑ i : Fin N, ((1 : ℝ) + ∑ j ∈ Finset.univ.erase i, (Real.cos ((phi i - phi j) / 2)) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, (Real.cos ((phi i - phi j) / 2)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => hrow i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hsum
  linarith

private lemma kuramotoR2_antiPhase (m : ℕ) :
    kuramotoR2 (antiPhaseConfig m) = 0 := by
  unfold kuramotoR2
  have hcos : ∑ k : Fin (m + m), Real.cos (antiPhaseConfig m k) = 0 := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin m, Real.cos (antiPhaseConfig m (Fin.castAdd m i)) = (m : ℝ) := by
      have : ∀ i : Fin m, Real.cos (antiPhaseConfig m (Fin.castAdd m i)) = 1 := by
        intro i
        unfold antiPhaseConfig
        simp [i.isLt]
      simp_rw [this]
      simp
    have h2 : ∑ j : Fin m, Real.cos (antiPhaseConfig m (Fin.natAdd m j)) = -(m : ℝ) := by
      have : ∀ j : Fin m, Real.cos (antiPhaseConfig m (Fin.natAdd m j)) = -1 := by
        intro j
        unfold antiPhaseConfig
        have hnot : ¬ ((Fin.natAdd m j).val < m) := by simp
        rw [if_neg hnot, Real.cos_pi]
      simp_rw [this]
      simp
    rw [h1, h2]
    ring
  have hsin : ∑ k : Fin (m + m), Real.sin (antiPhaseConfig m k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold antiPhaseConfig
    split_ifs <;> simp
  rw [hcos, hsin]
  simp

/-! ### Suite 1: Izhikevich Nullclines, Saddle-Node & Andronov-Hopf Bifurcations (`Eqs. 1-3`, `Table 1`) -/

theorem solution_izhikevich_nullclines_bifurcations_and_reset :
    (∀ I v : ℝ,
      izhVNullcline I v = (1 / 25 : ℝ) * (v + 125 / 2) ^ 2 + (I - 65 / 4)) ∧
    (∀ a b I v u : ℝ, 0 < a →
      ((izhDv I v u = 0 ∧ izhDu a b v u = 0) ↔
        (u = b * v ∧ (1 / 25 : ℝ) * v ^ 2 + (5 - b) * v + (140 + I) = 0))) ∧
    (∀ b I : ℝ, izhDiscriminant b I = (4 / 25 : ℝ) * (izhSaddleNodeI b - I)) ∧
    (∀ a b I v u : ℝ, 0 < a → izhSaddleNodeI b < I →
      izhDv I v u ≠ 0 ∨ izhDu a b v u ≠ 0) ∧
    (∀ a b : ℝ,
      izhDv (izhSaddleNodeI b) (izhSaddleNodeV b) (b * izhSaddleNodeV b) = 0 ∧
      izhDu a b (izhSaddleNodeV b) (b * izhSaddleNodeV b) = 0 ∧
      izhJacDet a b (izhSaddleNodeV b) = 0) ∧
    (∀ a b I : ℝ, 0 < a → I < izhSaddleNodeI b →
      izhLowerEqV b I < izhUpperEqV b I ∧
      izhDv I (izhLowerEqV b I) (b * izhLowerEqV b I) = 0 ∧
      izhDv I (izhUpperEqV b I) (b * izhUpperEqV b I) = 0 ∧
      izhJacDet a b (izhUpperEqV b I) < 0 ∧
      0 < izhJacDet a b (izhLowerEqV b I)) ∧
    (∀ a b : ℝ, 0 < a → a < b →
      izhHopfI a b < izhSaddleNodeI b ∧
      izhLowerEqV b (izhHopfI a b) = izhHopfV a ∧
      izhDv (izhHopfI a b) (izhHopfV a) (b * izhHopfV a) = 0 ∧
      izhJacTrace a (izhHopfV a) = 0 ∧
      izhJacDet a b (izhHopfV a) = a * (b - a) ∧
      0 < izhJacDet a b (izhHopfV a) ∧
      (∀ I : ℝ, I < izhHopfI a b → izhJacTrace a (izhLowerEqV b I) < 0) ∧
      (∀ I : ℝ, izhHopfI a b < I → I < izhSaddleNodeI b →
        0 < izhJacTrace a (izhLowerEqV b I))) ∧
    (izhSaddleNodeI (table1Neuron .excitatoryRS).b = 4 ∧
      izhSaddleNodeV (table1Neuron .excitatoryRS).b = -60 ∧
      izhHopfI (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b = 1519 / 400 ∧
      izhHopfV (table1Neuron .excitatoryRS).a = -249 / 4 ∧
      izhJacDet (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b (-249 / 4) =
        9 / 2500 ∧
      izhHopfI (table1Neuron .inhibitoryFS).a (table1Neuron .inhibitoryFS).b = 63 / 16 ∧
      izhHopfV (table1Neuron .inhibitoryFS).a = -245 / 4 ∧
      izhJacDet (table1Neuron .inhibitoryFS).a (table1Neuron .inhibitoryFS).b (-245 / 4) =
        1 / 100 ∧
      (∀ p : NeuronPopulation, ∀ v u : ℝ, (30 : ℝ) ≤ v →
        (izhReset (table1Neuron p).c (table1Neuron p).d v u).1 = -65 ∧
        u < (izhReset (table1Neuron p).c (table1Neuron p).d v u).2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I v
    unfold izhVNullcline
    ring
  · intro a b I v u ha
    unfold izhDv izhDu izhVNullcline izhUNullcline
    constructor
    · rintro ⟨hv, hu⟩
      have hbv : b * v - u = 0 := (mul_eq_zero.mp hu).resolve_left (ne_of_gt ha)
      have huv : u = b * v := by linarith
      refine ⟨huv, ?_⟩
      rw [huv] at hv
      linarith
    · rintro ⟨huv, hq⟩
      subst huv
      constructor <;> linarith
  · intro b I
    unfold izhDiscriminant izhSaddleNodeI
    ring
  · intro a b I v u ha hI
    by_contra h
    push Not at h
    rcases h with ⟨hv, hu⟩
    unfold izhDv izhVNullcline at hv
    unfold izhDu izhUNullcline at hu
    have hbv : b * v - u = 0 := (mul_eq_zero.mp hu).resolve_left (ne_of_gt ha)
    have hcomp :
        (1 / 25 : ℝ) * (v + (25 / 2 : ℝ) * (5 - b)) ^ 2 + (I - izhSaddleNodeI b) = 0 := by
      unfold izhSaddleNodeI
      linarith
    have hsq : 0 ≤ (1 / 25 : ℝ) * (v + (25 / 2 : ℝ) * (5 - b)) ^ 2 := by positivity
    linarith
  · intro a b
    unfold izhDv izhDu izhVNullcline izhUNullcline izhSaddleNodeI izhSaddleNodeV izhJacDet
    refine ⟨by ring, by ring, by ring⟩
  · intro a b I ha hI
    have hsub : 0 < izhSaddleNodeI b - I := sub_pos.mpr hI
    have hsqrt_pos : 0 < Real.sqrt (izhSaddleNodeI b - I) := Real.sqrt_pos.mpr hsub
    have hsq : Real.sqrt (izhSaddleNodeI b - I) ^ 2 = izhSaddleNodeI b - I :=
      Real.sq_sqrt (le_of_lt hsub)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold izhLowerEqV izhUpperEqV
      linarith
    · unfold izhDv izhVNullcline izhLowerEqV izhSaddleNodeV
      have hident :
          (1 / 25 : ℝ) * (-(25 / 2 : ℝ) * (5 - b) - 5 * Real.sqrt (izhSaddleNodeI b - I)) ^ 2 +
            5 * (-(25 / 2 : ℝ) * (5 - b) - 5 * Real.sqrt (izhSaddleNodeI b - I)) + 140 + I -
            b * (-(25 / 2 : ℝ) * (5 - b) - 5 * Real.sqrt (izhSaddleNodeI b - I)) =
          Real.sqrt (izhSaddleNodeI b - I) ^ 2 - (izhSaddleNodeI b - I) := by
        unfold izhSaddleNodeI
        ring
      rw [hident, hsq, sub_self]
    · unfold izhDv izhVNullcline izhUpperEqV izhSaddleNodeV
      have hident :
          (1 / 25 : ℝ) * (-(25 / 2 : ℝ) * (5 - b) + 5 * Real.sqrt (izhSaddleNodeI b - I)) ^ 2 +
            5 * (-(25 / 2 : ℝ) * (5 - b) + 5 * Real.sqrt (izhSaddleNodeI b - I)) + 140 + I -
            b * (-(25 / 2 : ℝ) * (5 - b) + 5 * Real.sqrt (izhSaddleNodeI b - I)) =
          Real.sqrt (izhSaddleNodeI b - I) ^ 2 - (izhSaddleNodeI b - I) := by
        unfold izhSaddleNodeI
        ring
      rw [hident, hsq, sub_self]
    · unfold izhJacDet izhUpperEqV izhSaddleNodeV
      have : a * (b - 5 - (2 / 25 : ℝ) * (-(25 / 2 : ℝ) * (5 - b) +
          5 * Real.sqrt (izhSaddleNodeI b - I))) =
        -(2 / 5 : ℝ) * a * Real.sqrt (izhSaddleNodeI b - I) := by ring
      rw [this]
      nlinarith
    · unfold izhJacDet izhLowerEqV izhSaddleNodeV
      have : a * (b - 5 - (2 / 25 : ℝ) * (-(25 / 2 : ℝ) * (5 - b) -
          5 * Real.sqrt (izhSaddleNodeI b - I))) =
        (2 / 5 : ℝ) * a * Real.sqrt (izhSaddleNodeI b - I) := by ring
      rw [this]
      positivity
  · intro a b ha hab
    have hba : 0 < b - a := sub_pos.mpr hab
    have htrace_eq : ∀ I : ℝ,
        izhJacTrace a (izhLowerEqV b I) =
          (b - a) - (2 / 5 : ℝ) * Real.sqrt (izhSaddleNodeI b - I) := by
      intro I
      unfold izhJacTrace izhLowerEqV izhSaddleNodeV
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold izhHopfI
      nlinarith
    · unfold izhLowerEqV izhHopfI izhHopfV izhSaddleNodeV
      have harg : izhSaddleNodeI b - (izhSaddleNodeI b - (25 / 4 : ℝ) * (b - a) ^ 2) =
          ((5 / 2 : ℝ) * (b - a)) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by linarith)]
      ring
    · unfold izhDv izhVNullcline izhHopfI izhHopfV izhSaddleNodeI
      ring
    · unfold izhJacTrace izhHopfV
      ring
    · unfold izhJacDet izhHopfV
      ring
    · unfold izhJacDet izhHopfV
      have : a * (b - 5 - (2 / 25 : ℝ) * (-(25 / 2 : ℝ) * (5 - a))) = a * (b - a) := by ring
      rw [this]
      exact mul_pos ha hba
    · intro I hI
      rw [htrace_eq]
      have hdiff : ((5 / 2 : ℝ) * (b - a)) ^ 2 < izhSaddleNodeI b - I := by
        unfold izhHopfI at hI
        nlinarith
      have hsqlt : (5 / 2 : ℝ) * (b - a) < Real.sqrt (izhSaddleNodeI b - I) := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (5 / 2 : ℝ) * (b - a))]
        exact Real.sqrt_lt_sqrt (by positivity) hdiff
      linarith
    · intro I hI1 hI2
      rw [htrace_eq]
      have hdiff : izhSaddleNodeI b - I < ((5 / 2 : ℝ) * (b - a)) ^ 2 := by
        unfold izhHopfI at hI1
        nlinarith
      have hsqlt : Real.sqrt (izhSaddleNodeI b - I) < (5 / 2 : ℝ) * (b - a) := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (5 / 2 : ℝ) * (b - a))]
        exact Real.sqrt_lt_sqrt (by linarith) hdiff
      linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold izhSaddleNodeI table1Neuron; norm_num
    · unfold izhSaddleNodeV table1Neuron; norm_num
    · unfold izhHopfI izhSaddleNodeI table1Neuron; norm_num
    · unfold izhHopfV table1Neuron; norm_num
    · unfold izhJacDet table1Neuron; norm_num
    · unfold izhHopfI izhSaddleNodeI table1Neuron; norm_num
    · unfold izhHopfV table1Neuron; norm_num
    · unfold izhJacDet table1Neuron; norm_num
    · intro p v u hv
      cases p <;> unfold izhReset table1Neuron <;> simp [hv]

/-! ### Suite 2: Bi-Exponential Chemical Synaptic Kernel & E/I Balance (`Eq. 4`, `Table 1`) -/

theorem solution_biexponential_synaptic_kernel_and_ei_balance :
    (∀ tf ts : ℝ, 0 < tf → tf < ts →
      synKernel tf ts 0 = 0 ∧
      (∀ s : ℝ, 0 < s → 0 < synKernel tf ts s) ∧
      (∀ s : ℝ, s < 0 → synKernel tf ts s < 0) ∧
      (∀ s : ℝ, 0 ≤ causalSynKernel tf ts s)) ∧
    (∀ tf ts : ℝ, 0 < tf → tf < ts →
      0 < synKernelPeakTime tf ts ∧
      synKernel tf ts (synKernelPeakTime tf ts) = synKernelPeakVal tf ts ∧
      HasDerivAt (synKernel tf ts) 0 (synKernelPeakTime tf ts) ∧
      (∀ s : ℝ, synKernel tf ts s ≤ synKernel tf ts (synKernelPeakTime tf ts))) ∧
    (∀ tf ts : ℝ, 0 < tf → tf < ts →
      synKernelCdf tf ts 0 = 0 ∧
      (∀ s : ℝ, HasDerivAt (synKernelCdf tf ts) (synKernel tf ts s) s) ∧
      (∀ T : ℝ, ∫ s in (0 : ℝ)..T, synKernel tf ts s = synKernelCdf tf ts T) ∧
      Filter.Tendsto (synKernelCdf tf ts) Filter.atTop (nhds 1)) ∧
    (∀ v_i D g s : ℝ, -75 < v_i → v_i < 0 → 0 < D → 0 < g → 0 < s →
      0 < singleSynCurrent v_i (table1Neuron .excitatoryRS).vRev D g
            tauFastTable1 tauSlowTable1 s ∧
      singleSynCurrent v_i (table1Neuron .inhibitoryFS).vRev D g
            tauFastTable1 tauSlowTable1 s < 0) ∧
    (∀ alpha gs kappa : ℝ, 0 < alpha → 0 < gs →
      ((1 - alpha) * gs = alpha * (kappa * gs) ↔ kappa = (1 - alpha) / alpha)) ∧
    (∀ gs : ℝ, (1 - (1 / 5 : ℝ)) * gs = (1 / 5 : ℝ) * (4 * gs)) ∧
    synKernelPeakTime tauFastTable1 tauSlowTable1 = (17 / 75 : ℝ) * Real.log (17 / 2) := by
  have hpeak_ratio : ∀ tf ts : ℝ, 0 < tf → tf < ts →
      Real.exp (-(synKernelPeakTime tf ts) / tf) =
        (tf / ts) * Real.exp (-(synKernelPeakTime tf ts) / ts) := by
    intro tf ts htf hlt
    have hts : 0 < ts := lt_trans htf hlt
    have hdiff : ts - tf ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have htf0 : tf ≠ 0 := ne_of_gt htf
    have hts0 : ts ≠ 0 := ne_of_gt hts
    have hexp_diff :
        -(synKernelPeakTime tf ts) / tf =
          -(synKernelPeakTime tf ts) / ts + Real.log (tf / ts) := by
      unfold synKernelPeakTime
      have hlog : Real.log (tf / ts) = -Real.log (ts / tf) := by
        rw [Real.log_div htf0 hts0, Real.log_div hts0 htf0]
        ring
      rw [hlog]
      field_simp [hdiff, htf0, hts0]
      ring
    rw [hexp_diff, Real.exp_add, Real.exp_log (div_pos htf hts)]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tf ts htf hlt
    have hts : 0 < ts := lt_trans htf hlt
    have hdiff : 0 < ts - tf := sub_pos.mpr hlt
    have hpos : ∀ s : ℝ, 0 < s → 0 < synKernel tf ts s := by
      intro s hs
      unfold synKernel
      refine div_pos ?_ hdiff
      have harg : -s / tf < -s / ts := by
        have h1 : s / ts < s / tf := div_lt_div_of_pos_left hs htf hlt
        linarith [neg_div tf s, neg_div ts s]
      linarith [Real.exp_lt_exp.mpr harg]
    have hneg : ∀ s : ℝ, s < 0 → synKernel tf ts s < 0 := by
      intro s hs
      unfold synKernel
      refine div_neg_of_neg_of_pos ?_ hdiff
      have h1 : (-s) / ts < (-s) / tf := div_lt_div_of_pos_left (neg_pos.mpr hs) htf hlt
      have harg : -s / ts < -s / tf := by
        simpa [neg_div] using h1
      linarith [Real.exp_lt_exp.mpr harg]
    refine ⟨by unfold synKernel; simp, hpos, hneg, ?_⟩
    intro s
    unfold causalSynKernel
    split_ifs with hs
    · rcases eq_or_lt_of_le hs with rfl | hsp
      · unfold synKernel; simp
      · exact le_of_lt (hpos s hsp)
    · exact le_refl 0
  · intro tf ts htf hlt
    have hts : 0 < ts := lt_trans htf hlt
    have hdiff : 0 < ts - tf := sub_pos.mpr hlt
    have hdiff0 : ts - tf ≠ 0 := ne_of_gt hdiff
    have hts0 : ts ≠ 0 := ne_of_gt hts
    have htf0 : tf ≠ 0 := ne_of_gt htf
    have hratio := hpeak_ratio tf ts htf hlt
    have hval : synKernel tf ts (synKernelPeakTime tf ts) = synKernelPeakVal tf ts := by
      unfold synKernel synKernelPeakVal
      rw [hratio]
      field_simp [hdiff0, hts0]
    refine ⟨?_, hval, ?_, ?_⟩
    · unfold synKernelPeakTime
      refine mul_pos (div_pos (mul_pos hts htf) hdiff) ?_
      exact Real.log_pos ((one_lt_div htf).mpr hlt)
    · have hd_s : HasDerivAt (fun s : ℝ => Real.exp (-s / ts))
          (-(1 / ts) * Real.exp (-(synKernelPeakTime tf ts) / ts))
          (synKernelPeakTime tf ts) := by
        have hlin : HasDerivAt (fun s : ℝ => -s / ts) (-(1 / ts)) (synKernelPeakTime tf ts) := by
          simpa [div_eq_mul_inv] using
            ((hasDerivAt_id (synKernelPeakTime tf ts)).neg.mul_const (ts⁻¹))
        have hcomp := hlin.exp
        convert hcomp using 1
        ring
      have hd_f : HasDerivAt (fun s : ℝ => Real.exp (-s / tf))
          (-(1 / tf) * Real.exp (-(synKernelPeakTime tf ts) / tf))
          (synKernelPeakTime tf ts) := by
        have hlin : HasDerivAt (fun s : ℝ => -s / tf) (-(1 / tf)) (synKernelPeakTime tf ts) := by
          simpa [div_eq_mul_inv] using
            ((hasDerivAt_id (synKernelPeakTime tf ts)).neg.mul_const (tf⁻¹))
        have hcomp := hlin.exp
        convert hcomp using 1
        ring
      have hd : HasDerivAt (synKernel tf ts)
          ((-(1 / ts) * Real.exp (-(synKernelPeakTime tf ts) / ts) -
            -(1 / tf) * Real.exp (-(synKernelPeakTime tf ts) / tf)) / (ts - tf))
          (synKernelPeakTime tf ts) := by
        unfold synKernel
        exact (hd_s.sub hd_f).div_const (ts - tf)
      convert hd using 1
      rw [hratio]
      field_simp [hdiff0, hts0, htf0]
      ring
    · intro s
      rw [hval]
      set x := s - synKernelPeakTime tf ts
      have hsx : s = synKernelPeakTime tf ts + x := by ring
      have hw1 : (0 : ℝ) ≤ tf / ts := le_of_lt (div_pos htf hts)
      have hw2 : (0 : ℝ) ≤ (ts - tf) / ts := le_of_lt (div_pos hdiff hts)
      have hwsum : tf / ts + (ts - tf) / ts = 1 := by
        field_simp [hts0]; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (-x / tf)) (Set.mem_univ (0 : ℝ)) hw1 hw2 hwsum
      have harg_eq : (tf / ts) • (-x / tf) + ((ts - tf) / ts) • (0 : ℝ) = -x / ts := by
        simp only [smul_eq_mul, mul_zero, add_zero]
        field_simp [htf0, hts0]
      rw [harg_eq, Real.exp_zero] at hconv
      simp only [smul_eq_mul, mul_one] at hconv
      have hexp_s : Real.exp (-s / ts) =
          Real.exp (-(synKernelPeakTime tf ts) / ts) * Real.exp (-x / ts) := by
        rw [hsx, ← Real.exp_add]
        congr 1
        ring
      have hexp_f : Real.exp (-s / tf) =
          (tf / ts) * Real.exp (-(synKernelPeakTime tf ts) / ts) * Real.exp (-x / tf) := by
        have hsplit : Real.exp (-s / tf) =
            Real.exp (-(synKernelPeakTime tf ts) / tf) * Real.exp (-x / tf) := by
          rw [hsx, ← Real.exp_add]
          congr 1
          ring
        rw [hsplit, hratio]
      unfold synKernel synKernelPeakVal
      rw [hexp_s, hexp_f]
      have ha_pos : 0 < Real.exp (-(synKernelPeakTime tf ts) / ts) := Real.exp_pos _
      have hnum :
          Real.exp (-(synKernelPeakTime tf ts) / ts) * Real.exp (-x / ts) -
            (tf / ts) * Real.exp (-(synKernelPeakTime tf ts) / ts) * Real.exp (-x / tf) ≤
          Real.exp (-(synKernelPeakTime tf ts) / ts) * ((ts - tf) / ts) := by
        have hstep : Real.exp (-x / ts) - (tf / ts) * Real.exp (-x / tf) ≤ (ts - tf) / ts := by
          linarith
        nlinarith
      calc (Real.exp (-(synKernelPeakTime tf ts) / ts) * Real.exp (-x / ts) -
              (tf / ts) * Real.exp (-(synKernelPeakTime tf ts) / ts) * Real.exp (-x / tf)) /
            (ts - tf)
          ≤ (Real.exp (-(synKernelPeakTime tf ts) / ts) * ((ts - tf) / ts)) / (ts - tf) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hdiff)
        _ = 1 / ts * Real.exp (-(synKernelPeakTime tf ts) / ts) := by
            field_simp [hdiff0, hts0]
  · intro tf ts htf hlt
    have hts : 0 < ts := lt_trans htf hlt
    have hdiff : 0 < ts - tf := sub_pos.mpr hlt
    have hdiff0 : ts - tf ≠ 0 := ne_of_gt hdiff
    have hts0 : ts ≠ 0 := ne_of_gt hts
    have htf0 : tf ≠ 0 := ne_of_gt htf
    have hcdf0 : synKernelCdf tf ts 0 = 0 := by
      unfold synKernelCdf
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      field_simp [hdiff0]
      ring
    have hderiv : ∀ s : ℝ, HasDerivAt (synKernelCdf tf ts) (synKernel tf ts s) s := by
      intro s
      have hd_s : HasDerivAt (fun x : ℝ => ts * Real.exp (-x / ts)) (-Real.exp (-s / ts)) s := by
        have hlin : HasDerivAt (fun x : ℝ => -x / ts) (-(1 / ts)) s := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id s).neg.mul_const (ts⁻¹))
        refine (hlin.exp.const_mul ts).congr_deriv ?_
        field_simp [hts0]
      have hd_f : HasDerivAt (fun x : ℝ => tf * Real.exp (-x / tf)) (-Real.exp (-s / tf)) s := by
        have hlin : HasDerivAt (fun x : ℝ => -x / tf) (-(1 / tf)) s := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id s).neg.mul_const (tf⁻¹))
        refine (hlin.exp.const_mul tf).congr_deriv ?_
        field_simp [htf0]
      unfold synKernelCdf
      refine ((hasDerivAt_const s (1 : ℝ)).sub ((hd_s.sub hd_f).div_const (ts - tf))).congr_deriv ?_
      unfold synKernel
      ring
    refine ⟨hcdf0, hderiv, ?_, ?_⟩
    · intro T
      have hcont : Continuous (synKernel tf ts) := by
        unfold synKernel
        fun_prop
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hcont.intervalIntegrable 0 T)
      rw [hint, hcdf0, sub_zero]
    · have ht_s : Filter.Tendsto (fun T : ℝ => Real.exp (-T / ts)) Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun T : ℝ => -T / ts) Filter.atTop Filter.atBot := by
          have : (fun T : ℝ => -T / ts) = fun T : ℝ => -(T * ts⁻¹) := by
            ext T; ring
          rw [this]
          exact Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.atTop_mul_const (inv_pos.mpr hts) Filter.tendsto_id)
        exact Real.tendsto_exp_atBot.comp hlin
      have ht_f : Filter.Tendsto (fun T : ℝ => Real.exp (-T / tf)) Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun T : ℝ => -T / tf) Filter.atTop Filter.atBot := by
          have : (fun T : ℝ => -T / tf) = fun T : ℝ => -(T * tf⁻¹) := by
            ext T; ring
          rw [this]
          exact Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.atTop_mul_const (inv_pos.mpr htf) Filter.tendsto_id)
        exact Real.tendsto_exp_atBot.comp hlin
      have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((ht_s.const_mul ts).sub (ht_f.const_mul tf)).div_const (ts - tf))
      unfold synKernelCdf
      simpa using hcomb
  · intro v_i D g s hlo hhi hD hg hs
    have hKpos : 0 < causalSynKernel tauFastTable1 tauSlowTable1 s := by
      unfold causalSynKernel synKernel tauFastTable1 tauSlowTable1
      rw [if_pos (le_of_lt hs)]
      refine div_pos ?_ (by norm_num)
      have harg : -s / (2 / 10 : ℝ) < -s / (17 / 10 : ℝ) := by linarith
      linarith [Real.exp_lt_exp.mpr harg]
    unfold singleSynCurrent table1Neuron
    refine ⟨?_, ?_⟩
    · have hv : 0 < (0 - v_i) / D := div_pos (by linarith) hD
      positivity
    · have hv : (-75 - v_i) / D < 0 := div_neg_of_neg_of_pos (by linarith) hD
      have hmul : 0 < g * causalSynKernel tauFastTable1 tauSlowTable1 s := mul_pos hg hKpos
      nlinarith
  · intro alpha gs kappa ha hgs
    have ha0 : alpha ≠ 0 := ne_of_gt ha
    have hgs0 : gs ≠ 0 := ne_of_gt hgs
    constructor
    · intro h
      have h1 : 1 - alpha = alpha * kappa := by nlinarith
      field_simp [ha0]
      linarith
    · intro h
      rw [h]
      field_simp [ha0]
  · intro gs
    ring
  · unfold synKernelPeakTime tauFastTable1 tauSlowTable1
    norm_num

/-! ### Suite 3: Temporally Shifted Soft-Bound STDP Invariance, Crossover & Drift (`Eq. 5`) -/

theorem solution_shifted_stdp_invariance_crossover_and_drift :
    (∀ (p : STDPParams) (tau g dt : ℝ),
      p.gMin ≤ g → g ≤ p.gMax →
      0 ≤ p.aPlus → p.aPlus ≤ 1 →
      0 ≤ p.aMinus → p.aMinus ≤ 1 →
      0 < p.tauPlus → 0 < p.tauMinus →
      p.gMin ≤ stdpUpdate p tau g dt ∧ stdpUpdate p tau g dt ≤ p.gMax) ∧
    (∀ (p : STDPParams) (tau g dt : ℝ),
      p.gMin < g → g < p.gMax →
      0 < p.aPlus → p.aPlus < 1 →
      0 < p.aMinus → p.aMinus < 1 →
      0 < p.tauPlus → 0 < p.tauMinus →
      p.gMin < stdpUpdate p tau g dt ∧ stdpUpdate p tau g dt < p.gMax) ∧
    (∀ (p : STDPParams) (tau g dt : ℝ),
      p.gMin < g → g < p.gMax →
      0 < p.aPlus → 0 < p.aMinus → 0 < p.tauPlus → 0 < p.tauMinus →
      (0 < stdpDelta p tau g dt ↔ tau < dt) ∧
      (stdpDelta p tau g dt < 0 ↔ dt ≤ tau)) ∧
    (∀ (p : STDPParams) (tau g1 g2 dt : ℝ),
      p.gMin < g1 → g1 < p.gMax → p.gMin < g2 → g2 < p.gMax →
      0 < p.aPlus → 0 < p.aMinus → 0 < p.tauPlus → 0 < p.tauMinus →
      (0 < tau → |dt| < tau →
        stdpDelta p tau g1 dt < 0 ∧ stdpDelta p tau g2 (-dt) < 0) ∧
      (dt ≠ 0 →
        stdpDelta p 0 g1 dt * stdpDelta p 0 g2 (-dt) < 0)) ∧
    (∀ (p : STDPParams) (g : ℝ),
      0 < p.aPlus → 0 < p.aMinus → 0 < p.tauPlus → 0 < p.tauMinus →
      (p.aPlus * p.tauPlus * (p.gMax - g) - p.aMinus * p.tauMinus * (g - p.gMin) = 0 ↔
        g = stdpDriftFixedPoint p)) ∧
    (stdpDriftFixedPoint table1STDP = 3 / 10) ∧
    (∀ (p : STDPParams) (tau g1 g2 dt : ℝ),
      0 ≤ p.aPlus → p.aPlus ≤ 1 →
      0 ≤ p.aMinus → p.aMinus ≤ 1 →
      0 < p.tauPlus → 0 < p.tauMinus →
      |stdpUpdate p tau g1 dt - stdpUpdate p tau g2 dt| ≤ |g1 - g2|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p tau g dt hg1 hg2 ha1 ha2 hb1 hb2 htp htm
    unfold stdpUpdate stdpDelta
    split_ifs with hlt
    · have hexp_pos : 0 < Real.exp (-(dt - tau) / p.tauPlus) := Real.exp_pos _
      have hexp_le : Real.exp (-(dt - tau) / p.tauPlus) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htp))
      have htheta_lo : 0 ≤ p.aPlus * Real.exp (-(dt - tau) / p.tauPlus) :=
        mul_nonneg ha1 (le_of_lt hexp_pos)
      have htheta_hi : p.aPlus * Real.exp (-(dt - tau) / p.tauPlus) ≤ 1 := by nlinarith
      constructor <;> nlinarith
    · have hexp_pos : 0 < Real.exp ((dt - tau) / p.tauMinus) := Real.exp_pos _
      have hexp_le : Real.exp ((dt - tau) / p.tauMinus) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htm))
      have htheta_lo : 0 ≤ p.aMinus * Real.exp ((dt - tau) / p.tauMinus) :=
        mul_nonneg hb1 (le_of_lt hexp_pos)
      have htheta_hi : p.aMinus * Real.exp ((dt - tau) / p.tauMinus) ≤ 1 := by nlinarith
      constructor <;> nlinarith
  · intro p tau g dt hg1 hg2 ha1 ha2 hb1 hb2 htp htm
    unfold stdpUpdate stdpDelta
    split_ifs with hlt
    · have hexp_pos : 0 < Real.exp (-(dt - tau) / p.tauPlus) := Real.exp_pos _
      have hexp_le : Real.exp (-(dt - tau) / p.tauPlus) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htp))
      have htheta_pos : 0 < p.aPlus * Real.exp (-(dt - tau) / p.tauPlus) := mul_pos ha1 hexp_pos
      have htheta_lt : p.aPlus * Real.exp (-(dt - tau) / p.tauPlus) < 1 := by nlinarith
      constructor <;> nlinarith
    · have hexp_pos : 0 < Real.exp ((dt - tau) / p.tauMinus) := Real.exp_pos _
      have hexp_le : Real.exp ((dt - tau) / p.tauMinus) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htm))
      have htheta_pos : 0 < p.aMinus * Real.exp ((dt - tau) / p.tauMinus) := mul_pos hb1 hexp_pos
      have htheta_lt : p.aMinus * Real.exp ((dt - tau) / p.tauMinus) < 1 := by nlinarith
      constructor <;> nlinarith
  · intro p tau g dt hg1 hg2 ha hb htp htm
    have hlt_pos : tau < dt → 0 < stdpDelta p tau g dt := by
      intro hlt
      unfold stdpDelta
      rw [if_pos hlt]
      have : 0 < p.gMax - g := sub_pos.mpr hg2
      positivity
    have hle_neg : dt ≤ tau → stdpDelta p tau g dt < 0 := by
      intro hle
      unfold stdpDelta
      rw [if_neg (not_lt.mpr hle)]
      have hpos : 0 < p.aMinus * (g - p.gMin) * Real.exp ((dt - tau) / p.tauMinus) :=
        mul_pos (mul_pos hb (sub_pos.mpr hg1)) (Real.exp_pos _)
      linarith
    refine ⟨⟨?_, hlt_pos⟩, ⟨?_, hle_neg⟩⟩
    · intro hpos
      by_contra hnot
      linarith [hle_neg (not_lt.mp hnot)]
    · intro hneg
      by_contra hnot
      linarith [hlt_pos (not_le.mp hnot)]
  · intro p tau g1 g2 dt hg1l hg1u hg2l hg2u ha hb htp htm
    refine ⟨?_, ?_⟩
    · intro htau habs
      have h1 : dt ≤ tau := le_of_lt (lt_of_le_of_lt (le_abs_self dt) habs)
      have h2 : -dt ≤ tau := le_of_lt (lt_of_le_of_lt (neg_le_abs dt) habs)
      unfold stdpDelta
      rw [if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
      have hp1 : 0 < p.aMinus * (g1 - p.gMin) * Real.exp ((dt - tau) / p.tauMinus) :=
        mul_pos (mul_pos hb (sub_pos.mpr hg1l)) (Real.exp_pos _)
      have hp2 : 0 < p.aMinus * (g2 - p.gMin) * Real.exp ((-dt - tau) / p.tauMinus) :=
        mul_pos (mul_pos hb (sub_pos.mpr hg2l)) (Real.exp_pos _)
      constructor <;> linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · unfold stdpDelta
        rw [if_neg (not_lt.mpr (le_of_lt hneg)), if_pos (neg_pos.mpr hneg)]
        have hp1 : 0 < p.aMinus * (g1 - p.gMin) * Real.exp ((dt - 0) / p.tauMinus) :=
          mul_pos (mul_pos hb (sub_pos.mpr hg1l)) (Real.exp_pos _)
        have hf1 : -p.aMinus * (g1 - p.gMin) * Real.exp ((dt - 0) / p.tauMinus) < 0 := by linarith
        have hf2 : 0 < p.aPlus * (p.gMax - g2) * Real.exp (-(-dt - 0) / p.tauPlus) :=
          mul_pos (mul_pos ha (sub_pos.mpr hg2u)) (Real.exp_pos _)
        nlinarith
      · unfold stdpDelta
        rw [if_pos hpos, if_neg (not_lt.mpr (by linarith))]
        have hf1 : 0 < p.aPlus * (p.gMax - g1) * Real.exp (-(dt - 0) / p.tauPlus) :=
          mul_pos (mul_pos ha (sub_pos.mpr hg1u)) (Real.exp_pos _)
        have hp2 : 0 < p.aMinus * (g2 - p.gMin) * Real.exp ((-dt - 0) / p.tauMinus) :=
          mul_pos (mul_pos hb (sub_pos.mpr hg2l)) (Real.exp_pos _)
        have hf2 : -p.aMinus * (g2 - p.gMin) * Real.exp ((-dt - 0) / p.tauMinus) < 0 := by linarith
        nlinarith
  · intro p g ha hb htp htm
    have hden : 0 < p.aPlus * p.tauPlus + p.aMinus * p.tauMinus := by positivity
    have hden0 : p.aPlus * p.tauPlus + p.aMinus * p.tauMinus ≠ 0 := ne_of_gt hden
    unfold stdpDriftFixedPoint
    constructor
    · intro h
      field_simp [hden0]
      linarith
    · intro h
      rw [h]
      field_simp [hden0]
      ring
  · unfold stdpDriftFixedPoint table1STDP
    norm_num
  · intro p tau g1 g2 dt ha1 ha2 hb1 hb2 htp htm
    unfold stdpUpdate stdpDelta
    split_ifs with hlt
    · have hexp_pos : 0 < Real.exp (-(dt - tau) / p.tauPlus) := Real.exp_pos _
      have hexp_le : Real.exp (-(dt - tau) / p.tauPlus) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htp))
      have hfac_lo : 0 ≤ 1 - p.aPlus * Real.exp (-(dt - tau) / p.tauPlus) := by nlinarith
      have hfac_hi : 1 - p.aPlus * Real.exp (-(dt - tau) / p.tauPlus) ≤ 1 := by nlinarith
      have hdiff :
          g1 + p.aPlus * (p.gMax - g1) * Real.exp (-(dt - tau) / p.tauPlus) -
            (g2 + p.aPlus * (p.gMax - g2) * Real.exp (-(dt - tau) / p.tauPlus)) =
          (1 - p.aPlus * Real.exp (-(dt - tau) / p.tauPlus)) * (g1 - g2) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg hfac_lo]
      nlinarith [abs_nonneg (g1 - g2)]
    · have hexp_pos : 0 < Real.exp ((dt - tau) / p.tauMinus) := Real.exp_pos _
      have hexp_le : Real.exp ((dt - tau) / p.tauMinus) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htm))
      have hfac_lo : 0 ≤ 1 - p.aMinus * Real.exp ((dt - tau) / p.tauMinus) := by nlinarith
      have hfac_hi : 1 - p.aMinus * Real.exp ((dt - tau) / p.tauMinus) ≤ 1 := by nlinarith
      have hdiff :
          g1 + -p.aMinus * (g1 - p.gMin) * Real.exp ((dt - tau) / p.tauMinus) -
            (g2 + -p.aMinus * (g2 - p.gMin) * Real.exp ((dt - tau) / p.tauMinus)) =
          (1 - p.aMinus * Real.exp ((dt - tau) / p.tauMinus)) * (g1 - g2) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg hfac_lo]
      nlinarith [abs_nonneg (g1 - g2)]

/-! ### Suite 4: Kuramoto `R^2` Bounds, Phase-Shift Invariance, `S(t)` Bridge & Avalanche Scaling (`Eqs. 6-7`, `Fig. 7`) -/

theorem solution_kuramoto_synchronization_order_and_avalanche_scaling :
    (∀ t t0 t1 : ℝ, t0 < t1 → t0 ≤ t → t ≤ t1 →
      0 ≤ spikePhase t t0 t1 ∧ spikePhase t t0 t1 ≤ 2 * Real.pi ∧
      spikePhase t0 t0 t1 = 0 ∧ spikePhase t1 t0 t1 = 2 * Real.pi) ∧
    (∀ {N : ℕ} (phi : Fin N → ℝ) (c : ℝ), 1 ≤ N →
      0 ≤ kuramotoR2 phi ∧ kuramotoR2 phi ≤ 1 ∧
      kuramotoR2 (fun i => phi i + c) = kuramotoR2 phi) ∧
    (∀ {N : ℕ} (phi0 : ℝ), 1 ≤ N →
      kuramotoR2 (fun _ : Fin N => phi0) = 1) ∧
    (∀ {N : ℕ} (phi : Fin N → ℝ), 1 ≤ N →
      syncOrderAllPairs phi = (1 + kuramotoR2 phi) / 2 ∧
      (1 / 2 : ℝ) ≤ syncOrderAllPairs phi ∧ syncOrderAllPairs phi ≤ 1) ∧
    (∀ {N : ℕ} (phi : Fin N → ℝ) (c : ℝ), 2 ≤ N →
      syncOrderCorrected phi =
        ((N : ℝ) - 2 + (N : ℝ) * kuramotoR2 phi) / (2 * ((N : ℝ) - 1)) ∧
      ((N : ℝ) - 2) / (2 * ((N : ℝ) - 1)) ≤ syncOrderCorrected phi ∧
      syncOrderCorrected phi ≤ 1 ∧
      ((1 / 2 : ℝ) ≤ syncOrderCorrected phi ↔ 1 / (N : ℝ) ≤ kuramotoR2 phi) ∧
      syncOrderCorrected (fun i => phi i + c) = syncOrderCorrected phi) ∧
    (∀ N s delta theta : ℝ, 0 < N → 0 < s → 0 < theta →
      N ^ (-delta) * (s / N ^ theta) ^ (-(avalancheBeta delta theta)) =
        s ^ (-(avalancheBeta delta theta))) ∧
    (avalancheBeta (42 / 25) (6 / 5) = 7 / 5 ∧
      (1 : ℝ) < avalancheBeta (42 / 25) (6 / 5) ∧
      avalancheBeta (42 / 25) (6 / 5) < 2 ∧
      (6 / 5 : ℝ) * (2 - avalancheBeta (42 / 25) (6 / 5)) = 18 / 25) ∧
    (∀ {K : ℕ} (gamma Ma : ℝ) (p M : Fin K → ℝ),
      0 < gamma → 0 < Ma →
      (∀ k, 0 < M k) →
      (∑ k : Fin K, p k = 1) →
      (∑ k : Fin K, p k * M k = Ma) →
      meanRevertingBranching gamma Ma Ma = 1 ∧
      ∑ k : Fin K, p k * M k * (meanRevertingBranching gamma Ma (M k) - 1) = 0) := by
  have hR2_eq : ∀ {N : ℕ} (phi : Fin N → ℝ), 1 ≤ N →
      kuramotoR2 phi =
        (∑ i : Fin N, ∑ j : Fin N, Real.cos (phi i - phi j)) / (N : ℝ) ^ 2 := by
    intro N phi hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold kuramotoR2
    rw [sum_cos_sub_eq_sq_add_sq]
    field_simp [hN0]
  have hR2_bounds : ∀ {N : ℕ} (phi : Fin N → ℝ), 1 ≤ N →
      0 ≤ kuramotoR2 phi ∧ kuramotoR2 phi ≤ 1 := by
    intro N phi hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · unfold kuramotoR2
      positivity
    · rw [hR2_eq phi hN]
      have hsum : ∑ i : Fin N, ∑ j : Fin N, Real.cos (phi i - phi j) ≤ (N : ℝ) ^ 2 := by
        calc ∑ i : Fin N, ∑ j : Fin N, Real.cos (phi i - phi j)
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Real.cos_le_one _
          _ = (N : ℝ) ^ 2 := by
              simp [sq]
      exact (div_le_one (sq_pos_of_pos hNpos)).mpr hsum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t t0 t1 h01 hlo hhi
    have hpos : 0 < t1 - t0 := sub_pos.mpr h01
    have hpi : 0 < Real.pi := Real.pi_pos
    unfold spikePhase
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 0 ≤ (t - t0) / (t1 - t0) := div_nonneg (by linarith) (le_of_lt hpos)
      positivity
    · have : (t - t0) / (t1 - t0) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      nlinarith
    · simp
    · rw [div_self (ne_of_gt hpos), mul_one]
  · intro N phi c hN
    refine ⟨(hR2_bounds phi hN).1, (hR2_bounds phi hN).2, ?_⟩
    rw [hR2_eq _ hN, hR2_eq _ hN]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  · intro N phi0 hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hR2_eq _ hN]
    simp [sub_self, Real.cos_zero, sq, hN0]
  · intro N phi hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbridge : syncOrderAllPairs phi = (1 + kuramotoR2 phi) / 2 := by
      unfold syncOrderAllPairs
      rw [sum_cos_half_sq_all, ← sum_cos_sub_eq_sq_add_sq, hR2_eq phi hN]
      field_simp [hN0]
    have hb := hR2_bounds phi hN
    refine ⟨hbridge, by linarith, by linarith⟩
  · intro N phi c hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hNm1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hNm1
    have hbridge :
        syncOrderCorrected phi =
          ((N : ℝ) - 2 + (N : ℝ) * kuramotoR2 phi) / (2 * ((N : ℝ) - 1)) := by
      unfold syncOrderCorrected
      rw [sum_offdiag_cos_half_sq, sum_cos_half_sq_all, ← sum_cos_sub_eq_sq_add_sq, hR2_eq phi hN1]
      field_simp [hN0, hNm1_ne]
      ring
    have hb := hR2_bounds phi hN1
    refine ⟨hbridge, ?_, ?_, ?_, ?_⟩
    · rw [hbridge]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      nlinarith
    · rw [hbridge, div_le_one (by linarith)]
      nlinarith
    · rw [hbridge]
      constructor
      · intro hge
        have h1 : (N : ℝ) - 1 ≤ (N : ℝ) - 2 + (N : ℝ) * kuramotoR2 phi := by
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((N : ℝ) - 1))).mp hge
          linarith
        exact (div_le_iff₀ hNpos).mpr (by nlinarith)
      · intro hge
        have h1 : 1 ≤ (N : ℝ) * kuramotoR2 phi := by
          have := (div_le_iff₀ hNpos).mp hge
          linarith
        exact (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((N : ℝ) - 1))).mpr (by linarith)
    · unfold syncOrderCorrected
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 2
      ring
  · intro N s delta theta hN hs hth
    unfold avalancheBeta
    have hth0 : theta ≠ 0 := ne_of_gt hth
    have hNpos : 0 < N ^ theta := Real.rpow_pos_of_pos hN theta
    rw [Real.div_rpow (le_of_lt hs) (le_of_lt hNpos), ← Real.rpow_mul (le_of_lt hN)]
    have hexp : theta * -(delta / theta) = -delta := by
      field_simp [hth0]
    rw [hexp]
    have hne : N ^ (-delta) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN (-delta))
    field_simp [hne]
  · unfold avalancheBeta
    norm_num
  · intro K gamma Ma p M _hgam hMa hM hp hmean
    refine ⟨?_, ?_⟩
    · unfold meanRevertingBranching
      rw [div_self (ne_of_gt hMa)]
      ring
    · have hterm : ∀ k : Fin K,
          p k * M k * (meanRevertingBranching gamma Ma (M k) - 1) =
            gamma * (p k * Ma - p k * M k) := by
        intro k
        unfold meanRevertingBranching
        have hMk : M k ≠ 0 := ne_of_gt (hM k)
        field_simp [hMk]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, hmean,
        sub_self, mul_zero]

/-! ### Suite 5: Verbatim Published Errata Audit (`arXiv:1907.09270`, `Paper_STDP.tex`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Eq. 7, sequ7): factor 2/(N(N-1)) with ordered sum i != j double-counts every pair,
    -- yielding S_printed = 2 * S_corrected and S_printed = 2 != 1 at complete synchrony
    (∀ {N : ℕ} (phi : Fin N → ℝ), syncOrderPrinted phi = 2 * syncOrderCorrected phi) ∧
    (∀ {N : ℕ} (phi0 : ℝ), 2 ≤ N →
      syncOrderPrinted (fun _ : Fin N => phi0) = 2 ∧
      syncOrderPrinted (fun _ : Fin N => phi0) ≠ 1) ∧
    -- Erratum 2 (Eq. 7 text): claim 0.5 <= S(t) <= 1 is false even after fixing normalization,
    -- with S_corrected = 0 < 1/2 at N = 2 anti-phase and S_corrected = (2m-2)/(2(2m-1)) < 1/2
    -- for every even N = 2m >= 2 (explicitly 249/499 < 1/2 for N = 500)
    (syncOrderCorrected (antiPhaseConfig 1) = 0 ∧
      syncOrderPrinted (antiPhaseConfig 1) = 0 ∧
      (∀ m : ℕ, 1 ≤ m →
        syncOrderCorrected (antiPhaseConfig m) =
          (((m + m : ℕ) : ℝ) - 2) / (2 * (((m + m : ℕ) : ℝ) - 1)) ∧
        syncOrderCorrected (antiPhaseConfig m) < 1 / 2) ∧
      syncOrderCorrected (antiPhaseConfig 250) = 249 / 499 ∧
      (249 / 499 : ℝ) < 1 / 2) ∧
    -- Erratum 3 (Section II below Table 1): printed RS Hopf threshold I_DC = 3.78 is wrong;
    -- exact smooth Hopf occurs at I_H = 1519/400 = 3.7975, and at I = 3.78 the lower rest
    -- equilibrium is still a strictly locally stable focus (tr(J) < 0, det(J) > 0)
    (izhHopfI (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b = 1519 / 400 ∧
      izhHopfI (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b - (189 / 50 : ℝ) =
        7 / 400 ∧
      izhJacTrace (table1Neuron .excitatoryRS).a
        (izhLowerEqV (table1Neuron .excitatoryRS).b (189 / 50)) < 0 ∧
      0 < izhJacDet (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b
        (izhLowerEqV (table1Neuron .excitatoryRS).b (189 / 50))) ∧
    -- Erratum 4 (Eq. 4, sequ4): missing causal Heaviside cutoff yields negative acausal kernel
    -- blowing up below -10^14 at s = -10 ms; factoring single V_0 outside sum_j fails for mixed E/I
    ((∀ s : ℝ, s < 0 → synKernel tauFastTable1 tauSlowTable1 s < 0) ∧
      synKernel tauFastTable1 tauSlowTable1 (-10) < -(10 ^ 14 : ℝ) ∧
      (∀ g : ℝ, 0 < g →
        ((table1Neuron .excitatoryRS).vRev - (-65 : ℝ)) * g +
          ((table1Neuron .inhibitoryFS).vRev - (-65 : ℝ)) * g ≠
          ((table1Neuron .excitatoryRS).vRev - (-65 : ℝ)) * (g + g) ∧
        ((table1Neuron .excitatoryRS).vRev - (-65 : ℝ)) * g +
          ((table1Neuron .inhibitoryFS).vRev - (-65 : ℝ)) * g ≠
          ((table1Neuron .inhibitoryFS).vRev - (-65 : ℝ)) * (g + g))) ∧
    -- Erratum 5 (Eq. 3/4 text & Eq. 5 trigger text): reset rule is Eq. 3 not Eq. 4, and
    -- pre-spike-only STDP updates (t_post <= t_pre) force dt = t_post - t_pre <= 0 <= tau,
    -- making the potentiation branch dt > tau strictly unreachable for all tau >= 0
    (∀ (tau g tPre tPost : ℝ), 0 ≤ tau → tPost ≤ tPre →
      table1STDP.gMin < g → g < table1STDP.gMax →
      stdpDelta table1STDP tau g (tPost - tPre) < 0) := by
  have hsync_corr_bridge : ∀ {N : ℕ} (phi : Fin N → ℝ), 2 ≤ N →
      syncOrderCorrected phi =
        ((N : ℝ) - 2 + (N : ℝ) * kuramotoR2 phi) / (2 * ((N : ℝ) - 1)) := by
    intro N phi hN
    exact (solution_kuramoto_synchronization_order_and_avalanche_scaling.2.2.2.2.1 phi 0 hN).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N phi
    unfold syncOrderPrinted syncOrderCorrected
    ring
  · intro N phi0 hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hR1 : kuramotoR2 (fun _ : Fin N => phi0) = 1 :=
      solution_kuramoto_synchronization_order_and_avalanche_scaling.2.2.1 phi0 (by omega)
    have hcorr : syncOrderCorrected (fun _ : Fin N => phi0) = 1 := by
      rw [hsync_corr_bridge _ hN, hR1]
      field_simp [hNm1]
      ring
    have hpr : syncOrderPrinted (fun _ : Fin N => phi0) = 2 := by
      have h2 : syncOrderPrinted (fun _ : Fin N => phi0) =
          2 * syncOrderCorrected (fun _ : Fin N => phi0) := by
        unfold syncOrderPrinted syncOrderCorrected; ring
      rw [h2, hcorr]
      norm_num
    exact ⟨hpr, by rw [hpr]; norm_num⟩
  · have hall : ∀ m : ℕ, 1 ≤ m →
        syncOrderCorrected (antiPhaseConfig m) =
          (((m + m : ℕ) : ℝ) - 2) / (2 * (((m + m : ℕ) : ℝ) - 1)) ∧
        syncOrderCorrected (antiPhaseConfig m) < 1 / 2 := by
      intro m hm
      have h2m : 2 ≤ m + m := by omega
      have hbr := hsync_corr_bridge (antiPhaseConfig m) h2m
      rw [kuramotoR2_antiPhase m, mul_zero, add_zero] at hbr
      refine ⟨hbr, ?_⟩
      rw [hbr]
      have hmR : (2 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast h2m
      have hden : 0 < 2 * (((m + m : ℕ) : ℝ) - 1) := by linarith
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      linarith
    refine ⟨?_, ?_, hall, ?_, by norm_num⟩
    · have h1 := (hall 1 (le_refl 1)).1
      norm_num at h1
      exact h1
    · have h1 := (hall 1 (le_refl 1)).1
      norm_num at h1
      unfold syncOrderPrinted syncOrderCorrected at *
      linarith
    · have h250 := (hall 250 (by omega)).1
      norm_num at h250
      exact h250
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold izhHopfI izhSaddleNodeI table1Neuron; norm_num
    · unfold izhHopfI izhSaddleNodeI table1Neuron; norm_num
    · have hlt : (189 / 50 : ℝ) <
          izhHopfI (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b := by
        unfold izhHopfI izhSaddleNodeI table1Neuron; norm_num
      have hhopf :=
        solution_izhikevich_nullclines_bifurcations_and_reset.2.2.2.2.2.2.1
          (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b
          (by unfold table1Neuron; norm_num) (by unfold table1Neuron; norm_num)
      exact hhopf.2.2.2.2.2.2.1 (189 / 50) hlt
    · have hsn : (189 / 50 : ℝ) < izhSaddleNodeI (table1Neuron .excitatoryRS).b := by
        unfold izhSaddleNodeI table1Neuron; norm_num
      have hdet :=
        solution_izhikevich_nullclines_bifurcations_and_reset.2.2.2.2.2.1
          (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b (189 / 50)
          (by unfold table1Neuron; norm_num) hsn
      exact hdet.2.2.2.2
  · refine ⟨?_, ?_, ?_⟩
    · intro s hs
      exact (solution_biexponential_synaptic_kernel_and_ei_balance.1
        tauFastTable1 tauSlowTable1
        (by unfold tauFastTable1; norm_num)
        (by unfold tauFastTable1 tauSlowTable1; norm_num)).2.2.1 s hs
    · unfold synKernel tauFastTable1 tauSlowTable1
      have harg_s : -(-10 : ℝ) / (17 / 10 : ℝ) = 100 / 17 := by norm_num
      have harg_f : -(-10 : ℝ) / (2 / 10 : ℝ) = 50 := by norm_num
      have hden : (17 / 10 : ℝ) - (2 / 10 : ℝ) = 3 / 2 := by norm_num
      rw [harg_s, harg_f, hden]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h6_pos : (0 : ℝ) < Real.exp 6 := Real.exp_pos 6
      have h6_ge : (2 : ℝ) ^ 6 ≤ Real.exp 6 := by
        have : Real.exp 6 = (Real.exp 1) ^ 6 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact pow_le_pow_left₀ (by norm_num) he1 6
      have h44_ge : (2 : ℝ) ^ 44 ≤ Real.exp 44 := by
        have : Real.exp 44 = (Real.exp 1) ^ 44 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact pow_le_pow_left₀ (by norm_num) he1 44
      have h50 : Real.exp 50 = Real.exp 6 * Real.exp 44 := by
        rw [← Real.exp_add]; norm_num
      have h100 : Real.exp (100 / 17) < Real.exp 6 :=
        Real.exp_lt_exp.mpr (by norm_num)
      have hdiff_gt : (2 : ℝ) ^ 6 * ((2 : ℝ) ^ 44 - 1) < Real.exp 50 - Real.exp (100 / 17) := by
        rw [h50]
        nlinarith
      linarith
    · intro g hg
      unfold table1Neuron
      constructor <;> linarith
  · intro tau g tPre tPost htau hord hg1 hg2
    have hdt : tPost - tPre ≤ tau := by linarith
    have hcross := solution_shifted_stdp_invariance_crossover_and_drift.2.2.1
      table1STDP tau g (tPost - tPre) hg1 hg2
      (by unfold table1STDP; norm_num) (by unfold table1STDP; norm_num)
      (by unfold table1STDP; norm_num) (by unfold table1STDP; norm_num)
    exact hcross.2.mpr hdt

end

end BioProblems.STDPAxonalDelayIzhikevichSync
