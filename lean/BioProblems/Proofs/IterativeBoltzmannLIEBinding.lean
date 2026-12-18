import BioProblems.Statements.IterativeBoltzmannLIEBinding

/-!
# Complete Machine-Verified Proofs for Automated Iterative Boltzmann-Weighted LIE Binding Affinity

Proves all 7 analytical theorem suites and all 4 verbatim-verified published errata for:
C. R. Vosmeer, R. Pool, M. F. van Stee, L. Peric-Hassler, N. P. E. Vermeulen & D. P. Geerke
(2014), *Int. J. Mol. Sci.* 15(1):798-816, PMC3907839, PMID:24413750, DOI:10.3390/ijms15010798.

Every theorem compiles with zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings
under `-DwarningAsError=true -DautoImplicit=false`, and depends strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.IterativeBoltzmannLIEBinding

noncomputable section

open Finset Filter Topology

/-! ### Helper Lemmas: Elementary Sharp Logarithm Bounds -/

private lemma log_ge_rational_of_ge_one {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hf_mono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have ht1 : t + 1 ≠ 0 := by linarith
      exact ((Real.continuousAt_log ht_pos.ne').sub
        ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.add continuousAt_const) ht1)).continuousWithinAt
    · intro t ht
      have ht_gt : 1 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt
      have ht1 : t + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hd2 : HasDerivAt (fun u => 2 * (u - 1) / (u + 1)) (4 / (t + 1) ^ 2) t := by
        have hnum : HasDerivAt (fun u : ℝ => 2 * (u - 1)) 2 t := by
          simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun u : ℝ => u + 1) 1 t := (hasDerivAt_id t).add_const 1
        refine (hnum.div hden ht1).congr_deriv ?_
        field_simp [ht1]
        ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_gt : 1 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt
      have ht1 : t + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hd2 : HasDerivAt (fun u => 2 * (u - 1) / (u + 1)) (4 / (t + 1) ^ 2) t := by
        have hnum : HasDerivAt (fun u : ℝ => 2 * (u - 1)) 2 t := by
          simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun u : ℝ => u + 1) 1 t := (hasDerivAt_id t).add_const 1
        refine (hnum.div hden ht1).congr_deriv ?_
        field_simp [ht1]
        ring
      have hderiv : deriv f t = t⁻¹ - 4 / (t + 1) ^ 2 := (hd1.sub hd2).deriv
      rw [hderiv]
      have hcalc : t⁻¹ - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
        field_simp [ht_pos.ne', ht1]
        ring
      rw [hcalc]
      positivity
  have h0 : f 1 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at h0
  dsimp only [f] at h0
  linarith

private lemma log_le_rational_of_ge_one {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 := by
  let g : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - Real.log t
  have hg_mono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      exact (((continuousAt_id.sub (continuousAt_inv₀ ht_pos.ne')).div_const 2).sub
        (Real.continuousAt_log ht_pos.ne')).continuousWithinAt
    · intro t ht
      have ht_gt : 1 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt
      have hd1 : HasDerivAt (fun u : ℝ => (u - u⁻¹) / 2) ((1 + t⁻¹ ^ 2) / 2) t := by
        have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_pos.ne'
        refine (((hasDerivAt_id t).sub hinv).div_const 2).congr_deriv ?_
        field_simp [ht_pos.ne']
        ring
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_gt : 1 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt
      have hd1 : HasDerivAt (fun u : ℝ => (u - u⁻¹) / 2) ((1 + t⁻¹ ^ 2) / 2) t := by
        have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_pos.ne'
        refine (((hasDerivAt_id t).sub hinv).div_const 2).congr_deriv ?_
        field_simp [ht_pos.ne']
        ring
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hderiv : deriv g t = (1 + t⁻¹ ^ 2) / 2 - t⁻¹ := (hd1.sub hd2).deriv
      rw [hderiv]
      have hcalc : (1 + t⁻¹ ^ 2) / 2 - t⁻¹ = (t - 1) ^ 2 / (2 * t ^ 2) := by
        field_simp [ht_pos.ne']
        ring
      rw [hcalc]
      positivity
  have h0 : g 1 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h0
  dsimp only [g] at h0
  linarith

private lemma log_three_bounds : (1098607 : ℝ) / 1000000 < Real.log 3 ∧ Real.log 3 < 1098615 / 1000000 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hr_ge : (1 : ℝ) ≤ 256 / 243 := by norm_num
  have hr_lo := log_ge_rational_of_ge_one hr_ge
  have hr_hi := log_le_rational_of_ge_one hr_ge
  have hlog_eq : Real.log (256 / 243 : ℝ) = 8 * Real.log 2 - 5 * Real.log 3 := by
    have h256 : (256 : ℝ) = 2 ^ 8 := by norm_num
    have h243 : (243 : ℝ) = 3 ^ 5 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h256, h243, Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog_eq] at hr_lo hr_hi
  constructor <;> linarith

private lemma log_five_bounds : (1609437 : ℝ) / 1000000 < Real.log 5 ∧ Real.log 5 < 1609439 / 1000000 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hr_ge : (1 : ℝ) ≤ 128 / 125 := by norm_num
  have hr_lo := log_ge_rational_of_ge_one hr_ge
  have hr_hi := log_le_rational_of_ge_one hr_ge
  have hlog_eq : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
    have h128 : (128 : ℝ) = 2 ^ 7 := by norm_num
    have h125 : (125 : ℝ) = 5 ^ 3 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h128, h125, Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog_eq] at hr_lo hr_hi
  constructor <;> linarith

private lemma log_seven_bounds : (1945907 : ℝ) / 1000000 < Real.log 7 ∧ Real.log 7 < 1945913 / 1000000 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3 := log_three_bounds
  have hr_ge : (1 : ℝ) ≤ 49 / 48 := by norm_num
  have hr_lo := log_ge_rational_of_ge_one hr_ge
  have hr_hi := log_le_rational_of_ge_one hr_ge
  have hlog_eq : Real.log (49 / 48 : ℝ) = 2 * Real.log 7 - (4 * Real.log 2 + Real.log 3) := by
    have h49 : (49 : ℝ) = 7 ^ 2 := by norm_num
    have h48 : (48 : ℝ) = 2 ^ 4 * 3 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h49, h48, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog_eq] at hr_lo hr_hi
  constructor <;> linarith

/-! ### Helper Lemmas: Boltzmann Partition & Simplex Core -/

private lemma boltzmannPartition_pos {N : ℕ} (hN : 0 < N) (θ : ℝ) (g : Fin N → ℝ) :
    0 < boltzmannPartition θ g := by
  unfold boltzmannPartition
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty

private lemma boltzmannPartitionBeta_pos {N : ℕ} (hN : 0 < N) (invT : ℝ) (g : Fin N → ℝ) :
    0 < boltzmannPartitionBeta invT g := by
  unfold boltzmannPartitionBeta
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty

private lemma boltzmannWeight_pos {N : ℕ} (hN : 0 < N) (θ : ℝ) (g : Fin N → ℝ) (i : Fin N) :
    0 < boltzmannWeight θ g i := by
  unfold boltzmannWeight
  exact div_pos (Real.exp_pos _) (boltzmannPartition_pos hN θ g)

private lemma boltzmannWeightBeta_pos {N : ℕ} (hN : 0 < N) (invT : ℝ) (g : Fin N → ℝ) (i : Fin N) :
    0 < boltzmannWeightBeta invT g i := by
  unfold boltzmannWeightBeta
  exact div_pos (Real.exp_pos _) (boltzmannPartitionBeta_pos hN invT g)

private lemma boltzmannWeight_sum_one {N : ℕ} (hN : 0 < N) (θ : ℝ) (g : Fin N → ℝ) :
    ∑ i : Fin N, boltzmannWeight θ g i = 1 := by
  unfold boltzmannWeight
  rw [← Finset.sum_div]
  exact div_self (boltzmannPartition_pos hN θ g).ne'

private lemma boltzmannWeightBeta_sum_one {N : ℕ} (hN : 0 < N) (invT : ℝ) (g : Fin N → ℝ) :
    ∑ i : Fin N, boltzmannWeightBeta invT g i = 1 := by
  unfold boltzmannWeightBeta
  rw [← Finset.sum_div]
  exact div_self (boltzmannPartitionBeta_pos hN invT g).ne'

private lemma boltzmannWeight_le_one {N : ℕ} (hN : 0 < N) (θ : ℝ) (g : Fin N → ℝ) (i : Fin N) :
    boltzmannWeight θ g i ≤ 1 := by
  unfold boltzmannWeight
  rw [div_le_one (boltzmannPartition_pos hN θ g)]
  unfold boltzmannPartition
  exact Finset.single_le_sum (f := fun j : Fin N => Real.exp (-g j / θ))
    (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)

private lemma boltzmannWeight_lt_one_of_two_le {N : ℕ} (hN : 2 ≤ N) (θ : ℝ) (g : Fin N → ℝ)
    (i : Fin N) : boltzmannWeight θ g i < 1 := by
  have hNpos : 0 < N := by omega
  unfold boltzmannWeight
  rw [div_lt_one (boltzmannPartition_pos hNpos θ g)]
  unfold boltzmannPartition
  obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ i := by
    by_cases h0 : (⟨0, hNpos⟩ : Fin N) = i
    · exact ⟨⟨1, by omega⟩, by
        intro h
        rw [← h0] at h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        omega⟩
    · exact ⟨⟨0, hNpos⟩, h0⟩
  have hsplit :
      Real.exp (-g i / θ) + Real.exp (-g j / θ) ≤ ∑ k : Fin N, Real.exp (-g k / θ) := by
    have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin N => Real.exp (-g k / θ))
      hsub (fun k _ _ => (Real.exp_pos _).le)
    rw [Finset.sum_pair hj.symm] at hsum
    exact hsum
  linarith [Real.exp_pos (-g j / θ)]

private lemma boltzmannWeight_shift {N : ℕ} (θ : ℝ) (g : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    boltzmannWeight θ (fun j => g j + c) i = boltzmannWeight θ g i := by
  unfold boltzmannWeight boltzmannPartition
  have hexp : ∀ j : Fin N, Real.exp (-(g j + c) / θ) = Real.exp (-c / θ) * Real.exp (-g j / θ) := by
    intro j
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos (-c / θ)).ne'

/-! ### Suite 1: Boltzmann Weight Simplex, Shift Invariance & Thermal Limits (Eq. 2) -/

/-- **Theorem 1 (Boltzmann Weight Simplex, Offset Invariance & Sharp Thermal Limits, Eq. 2)**:
    For any `N > 0`, thermal energy `theta > 0`, and pose free energies `g : Fin N -> R`:
    (1) strict positivity `0 < W_i <= 1` (and `W_i < 1` whenever `N >= 2`);
    (2) exact simplex normalization `sum_i W_i = 1`;
    (3) exact shift / constant-offset `gamma` invariance `W_i(g + c) = W_i(g)`;
    (4) exact pairwise exponential ratio `W_i / W_j = exp((g_j - g_i)/theta)` and order reversal
        `g_i <= g_j <-> W_j <= W_i`;
    (5) high-temperature uniform limit `W_i(theta) -> 1/N` as `theta -> +infty`;
    (6) low-temperature winner-take-all concentration around any unique ground-state pose `i0`:
        as `theta -> 0+`, `W_{i0}(theta) -> 1`, `W_j(theta) -> 0` (`j != i0`), and
        `DeltaG_weighted(theta) -> g_{i0}`. -/
theorem solution_boltzmann_simplex_and_limits {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) :
    (∀ θ > 0, (∀ i, 0 < boltzmannWeight θ g i ∧ boltzmannWeight θ g i ≤ 1) ∧
      (2 ≤ N → ∀ i, boltzmannWeight θ g i < 1) ∧
      (∑ i : Fin N, boltzmannWeight θ g i = 1) ∧
      (∀ c i, boltzmannWeight θ (fun j => g j + c) i = boltzmannWeight θ g i) ∧
      (∀ i j, boltzmannWeight θ g i / boltzmannWeight θ g j = Real.exp ((g j - g i) / θ)) ∧
      (∀ i j, g i ≤ g j ↔ boltzmannWeight θ g j ≤ boltzmannWeight θ g i)) ∧
    (∀ i : Fin N, Tendsto (fun θ => boltzmannWeight θ g i) atTop (nhds (1 / (N : ℝ)))) ∧
    (∀ i₀ : Fin N, (∀ j : Fin N, j ≠ i₀ → g i₀ < g j) →
      Tendsto (fun θ => boltzmannWeight θ g i₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      (∀ j : Fin N, j ≠ i₀ →
        Tendsto (fun θ => boltzmannWeight θ g j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      Tendsto (fun θ => weightedFreeEnergy θ g) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g i₀))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    refine ⟨fun i => ⟨boltzmannWeight_pos hN θ g i, boltzmannWeight_le_one hN θ g i⟩,
      fun h2 i => boltzmannWeight_lt_one_of_two_le h2 θ g i,
      boltzmannWeight_sum_one hN θ g,
      fun c i => boltzmannWeight_shift θ g c i, ?_, ?_⟩
    · intro i j
      unfold boltzmannWeight
      rw [div_div_div_cancel_right₀ (boltzmannPartition_pos hN θ g).ne', ← Real.exp_sub]
      congr 1
      ring
    · intro i j
      unfold boltzmannWeight
      rw [div_le_div_iff_of_pos_right (boltzmannPartition_pos hN θ g), Real.exp_le_exp]
      constructor
      · intro hij
        exact div_le_div_of_nonneg_right (neg_le_neg hij) hθ.le
      · intro hdiv
        have hneg : -g j ≤ -g i := by
          have := mul_le_mul_of_nonneg_right hdiv hθ.le
          rwa [div_mul_cancel₀ _ hθ.ne', div_mul_cancel₀ _ hθ.ne'] at this
        linarith
  · intro i
    have hexp_one : ∀ j : Fin N, Tendsto (fun θ : ℝ => Real.exp (-g j / θ)) atTop (nhds 1) := by
      intro j
      have hdiv : Tendsto (fun θ : ℝ => -g j / θ) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
    have hsum : Tendsto (fun θ : ℝ => boltzmannPartition θ g) atTop (nhds (N : ℝ)) := by
      unfold boltzmannPartition
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin N)) (fun j _ => hexp_one j)
      simpa using h
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact (hexp_one i).div hsum hN_ne
  · intro i₀ hmin
    have hrel_zero : ∀ j : Fin N, j ≠ i₀ →
        Tendsto (fun θ : ℝ => Real.exp (-(g j - g i₀) / θ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      intro j hj
      have hpos : 0 < g j - g i₀ := sub_pos.mpr (hmin j hj)
      have hinv : Tendsto (fun θ : ℝ => θ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_inv_nhdsGT_zero
      have hmul : Tendsto (fun θ : ℝ => (g j - g i₀) * θ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        hinv.const_mul_atTop hpos
      have hneg : Tendsto (fun θ : ℝ => -(g j - g i₀) / θ) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
        have h := tendsto_neg_atTop_atBot.comp hmul
        refine h.congr (fun θ => ?_)
        dsimp only [Function.comp_apply]
        ring
      exact Real.tendsto_exp_atBot.comp hneg
    have hZshift :
        Tendsto (fun θ : ℝ => boltzmannPartition θ (fun j => g j - g i₀))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      unfold boltzmannPartition
      have hterm : ∀ j : Fin N,
          Tendsto (fun θ : ℝ => Real.exp (-(g j - g i₀) / θ)) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (if j = i₀ then (1 : ℝ) else 0)) := by
        intro j
        by_cases hj : j = i₀
        · subst hj
          simp only [sub_self, neg_zero, zero_div, Real.exp_zero, ↓reduceIte]
          exact tendsto_const_nhds
        · simp only [hj, ↓reduceIte]
          exact hrel_zero j hj
      have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) (fun j _ => hterm j)
      simpa using hsum
    have hshift_eq : ∀ (θ : ℝ) (k : Fin N),
        boltzmannWeight θ g k = boltzmannWeight θ (fun j => g j - g i₀) k := by
      intro θ k
      simpa [sub_eq_add_neg] using (boltzmannWeight_shift θ g (-g i₀) k).symm
    have hwi0 : Tendsto (fun θ => boltzmannWeight θ g i₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Tendsto (fun θ => boltzmannWeight θ (fun j => g j - g i₀) i₀)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 1)) := by
        unfold boltzmannWeight
        have hnum' : Tendsto (fun θ : ℝ => Real.exp (-(g i₀ - g i₀) / θ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simp
        exact hnum'.div hZshift one_ne_zero
      rw [div_one] at h1
      exact h1.congr (fun θ => (hshift_eq θ i₀).symm)
    have hwj : ∀ j : Fin N, j ≠ i₀ →
        Tendsto (fun θ => boltzmannWeight θ g j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      intro j hj
      have h0 : Tendsto (fun θ => boltzmannWeight θ (fun k => g k - g i₀) j)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / 1)) := by
        unfold boltzmannWeight
        exact (hrel_zero j hj).div hZshift one_ne_zero
      rw [zero_div] at h0
      exact h0.congr (fun θ => (hshift_eq θ j).symm)
    have havg : Tendsto (fun θ => weightedFreeEnergy θ g) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g i₀)) := by
      unfold weightedFreeEnergy
      have hterm : ∀ j : Fin N,
          Tendsto (fun θ => boltzmannWeight θ g j * g j) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (if j = i₀ then g i₀ else 0)) := by
        intro j
        by_cases hj : j = i₀
        · subst hj
          simpa using hwi0.mul_const (g j)
        · simp only [hj, ↓reduceIte]
          simpa using (hwj j hj).mul_const (g j)
      have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) (fun j _ => hterm j)
      simpa using hsum
    exact ⟨hwi0, hwj, havg⟩

/-! ### Suite 2: Exact Gibbs-Bogoliubov Inter-Basin Entropy Gap & Variational Principle -/

/-- **Theorem 2 (Gibbs-Bogoliubov Inter-Basin Entropy Gap & Variational Optimality, Eqs. 2-3)**:
    For any `N > 0`, `theta > 0`, and pose free energies `g : Fin N -> R`:
    (1) Exact identity `DeltaG_weighted = DeltaG_statmech + theta * H(W)`;
    (2) Exact Shannon entropy bounds `0 <= H(W) <= ln N`, strict positivity `0 < H(W)` for
        `N >= 2`, and exact saturation `H(W) = ln N` for degenerate poses;
    (3) Strict systematic overestimation `DeltaG_statmech <= DeltaG_weighted` (strictly `<` for
        `N >= 2`), lower bound `DeltaG_statmech <= g_i` (strictly `<` for `N >= 2`), and convex-hull
        sandwich `min g <= DeltaG_weighted <= max g`;
    (4) Global Gibbs-Bogoliubov variational principle: for every strictly positive probability
        simplex vector `p`, `F_var(p) - DeltaG_statmech = theta * D_KL(p || W) >= 0`, with
        equality iff `p = W`;
    (5) Quantitative CYP 2D6 6-pose ceiling at `T = 300 K`: `R T ln 6 > 4.46 kJ/mol` (exceeding
        chemical accuracy `1 kcal/mol = 4.184 kJ/mol` and Vosmeer et al.'s `3.9 kJ/mol` RMSE). -/
theorem solution_gibbs_bogoliubov_entropy_gap {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    (g : Fin N → ℝ) :
    (weightedFreeEnergy θ g = statMechFreeEnergy θ g + θ * shannonEntropy (boltzmannWeight θ g)) ∧
    (0 ≤ shannonEntropy (boltzmannWeight θ g) ∧
      (2 ≤ N → 0 < shannonEntropy (boltzmannWeight θ g)) ∧
      shannonEntropy (boltzmannWeight θ g) ≤ Real.log (N : ℝ) ∧
      (∀ c : ℝ, shannonEntropy (boltzmannWeight θ (fun _ : Fin N => c)) = Real.log (N : ℝ))) ∧
    (statMechFreeEnergy θ g ≤ weightedFreeEnergy θ g ∧
      (2 ≤ N → statMechFreeEnergy θ g < weightedFreeEnergy θ g) ∧
      (∀ i, statMechFreeEnergy θ g ≤ g i) ∧
      (2 ≤ N → ∀ i, statMechFreeEnergy θ g < g i) ∧
      (∀ m, (∀ i, m ≤ g i) → m ≤ weightedFreeEnergy θ g) ∧
      (∀ M, (∀ i, g i ≤ M) → weightedFreeEnergy θ g ≤ M)) ∧
    (∀ p : Fin N → ℝ, (∀ i, 0 < p i) → (∑ i : Fin N, p i = 1) →
      variationalFreeEnergy θ g p - statMechFreeEnergy θ g = θ * klDivergence p (boltzmannWeight θ g) ∧
      0 ≤ klDivergence p (boltzmannWeight θ g) ∧
      (klDivergence p (boltzmannWeight θ g) = 0 ↔ p = boltzmannWeight θ g)) ∧
    ((446 : ℝ) / 100 < (paperGasConst * paperTempMD) * Real.log 6) := by
  have hZpos : 0 < boltzmannPartition θ g := boltzmannPartition_pos hN θ g
  have hWsum : ∑ i : Fin N, boltzmannWeight θ g i = 1 := boltzmannWeight_sum_one hN θ g
  -- Core entropy-gap identity
  have hgap : weightedFreeEnergy θ g =
      statMechFreeEnergy θ g + θ * shannonEntropy (boltzmannWeight θ g) := by
    unfold weightedFreeEnergy statMechFreeEnergy shannonEntropy
    have hlogW : ∀ i : Fin N,
        Real.log (boltzmannWeight θ g i) = -g i / θ - Real.log (boltzmannPartition θ g) := by
      intro i
      unfold boltzmannWeight
      rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    have hsum : ∑ i : Fin N, boltzmannWeight θ g i * Real.log (boltzmannWeight θ g i) =
        -(1 / θ) * (∑ i : Fin N, boltzmannWeight θ g i * g i) - Real.log (boltzmannPartition θ g) := by
      simp_rw [hlogW]
      have hexp : ∀ i : Fin N,
          boltzmannWeight θ g i * (-g i / θ - Real.log (boltzmannPartition θ g)) =
            -(1 / θ) * (boltzmannWeight θ g i * g i) -
              boltzmannWeight θ g i * Real.log (boltzmannPartition θ g) := fun i => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hWsum, one_mul]
    rw [hsum]
    field_simp [hθ.ne']
    ring
  -- Entropy nonnegativity & strict positivity for N >= 2
  have hH_nonneg : 0 ≤ shannonEntropy (boltzmannWeight θ g) := by
    unfold shannonEntropy
    rw [neg_nonneg]
    refine Finset.sum_nonpos (fun i _ => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (boltzmannWeight_pos hN θ g i).le
      (Real.log_nonpos (boltzmannWeight_pos hN θ g i).le (boltzmannWeight_le_one hN θ g i))
  have hH_pos : 2 ≤ N → 0 < shannonEntropy (boltzmannWeight θ g) := by
    intro h2
    unfold shannonEntropy
    rw [neg_pos]
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Finset.sum_neg (fun i _ =>
      mul_neg_of_pos_of_neg (boltzmannWeight_pos hN θ g i)
        (Real.log_neg (boltzmannWeight_pos hN θ g i) (boltzmannWeight_lt_one_of_two_le h2 θ g i)))
      Finset.univ_nonempty
  -- Entropy upper bound H(W) <= ln N via Gibbs' inequality (sum W_i ln(1/(N W_i)) <= sum W_i (1/(N W_i) - 1) = 0)
  have hH_le_logN : shannonEntropy (boltzmannWeight θ g) ≤ Real.log (N : ℝ) := by
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hterm : ∀ i : Fin N,
        boltzmannWeight θ g i * Real.log (1 / ((N : ℝ) * boltzmannWeight θ g i)) ≤
          1 / (N : ℝ) - boltzmannWeight θ g i := by
      intro i
      have hwi := boltzmannWeight_pos hN θ g i
      have harg : 0 < 1 / ((N : ℝ) * boltzmannWeight θ g i) := by positivity
      have hle := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hle hwi.le
      refine le_trans hmul ?_
      have hsimp : boltzmannWeight θ g i * (1 / ((N : ℝ) * boltzmannWeight θ g i) - 1) =
          1 / (N : ℝ) - boltzmannWeight θ g i := by
        field_simp [hwi.ne', hNposR.ne']
      exact hsimp.le
    have hsum_le := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hrhs : ∑ i : Fin N, (1 / (N : ℝ) - boltzmannWeight θ g i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hWsum]
      field_simp [hNposR.ne']
      ring
    have hlhs : ∑ i : Fin N, boltzmannWeight θ g i * Real.log (1 / ((N : ℝ) * boltzmannWeight θ g i)) =
        shannonEntropy (boltzmannWeight θ g) - Real.log (N : ℝ) := by
      unfold shannonEntropy
      have hlog : ∀ i : Fin N,
          boltzmannWeight θ g i * Real.log (1 / ((N : ℝ) * boltzmannWeight θ g i)) =
            -(boltzmannWeight θ g i * Real.log (boltzmannWeight θ g i)) -
              boltzmannWeight θ g i * Real.log (N : ℝ) := by
        intro i
        have hwi := boltzmannWeight_pos hN θ g i
        rw [one_div, Real.log_inv, Real.log_mul hNposR.ne' hwi.ne']
        ring
      simp_rw [hlog, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hWsum, one_mul]
    linarith
  -- Degenerate saturation H(W_const) = ln N
  have hH_const : ∀ c : ℝ, shannonEntropy (boltzmannWeight θ (fun _ : Fin N => c)) = Real.log (N : ℝ) := by
    intro c
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hWconst : ∀ i : Fin N, boltzmannWeight θ (fun _ : Fin N => c) i = 1 / (N : ℝ) := by
      intro i
      unfold boltzmannWeight boltzmannPartition
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNposR.ne', (Real.exp_pos (-c / θ)).ne']
    unfold shannonEntropy
    simp_rw [hWconst, one_div, Real.log_inv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNposR.ne']
  -- Statmech <= g_i and convex hull bounds
  have hstat_le : ∀ i : Fin N, statMechFreeEnergy θ g ≤ g i := by
    intro i
    unfold statMechFreeEnergy
    have hle : Real.exp (-g i / θ) ≤ boltzmannPartition θ g := by
      unfold boltzmannPartition
      exact Finset.single_le_sum (f := fun j : Fin N => Real.exp (-g j / θ))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hθ.le)
    have hsimp : -θ * (-g i / θ) = g i := by field_simp [hθ.ne']
    linarith
  have hstat_lt : 2 ≤ N → ∀ i : Fin N, statMechFreeEnergy θ g < g i := by
    intro h2 i
    unfold statMechFreeEnergy
    have hlt_w := boltzmannWeight_lt_one_of_two_le h2 θ g i
    unfold boltzmannWeight at hlt_w
    rw [div_lt_one hZpos] at hlt_w
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt_w
    rw [Real.log_exp] at hlog
    have hmul := mul_lt_mul_of_neg_left hlog (neg_lt_zero.mpr hθ)
    have hsimp : -θ * (-g i / θ) = g i := by field_simp [hθ.ne']
    linarith
  have hmin_bound : ∀ m, (∀ i, m ≤ g i) → m ≤ weightedFreeEnergy θ g := by
    intro m hm
    unfold weightedFreeEnergy
    calc m = ∑ i : Fin N, boltzmannWeight θ g i * m := by rw [← Finset.sum_mul, hWsum, one_mul]
      _ ≤ ∑ i : Fin N, boltzmannWeight θ g i * g i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hm i) (boltzmannWeight_pos hN θ g i).le)
  have hmax_bound : ∀ M, (∀ i, g i ≤ M) → weightedFreeEnergy θ g ≤ M := by
    intro M hM
    unfold weightedFreeEnergy
    calc ∑ i : Fin N, boltzmannWeight θ g i * g i
        ≤ ∑ i : Fin N, boltzmannWeight θ g i * M :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hM i) (boltzmannWeight_pos hN θ g i).le)
      _ = M := by rw [← Finset.sum_mul, hWsum, one_mul]
  -- Gibbs-Bogoliubov variational optimality & KL divergence
  have hvar : ∀ p : Fin N → ℝ, (∀ i, 0 < p i) → (∑ i : Fin N, p i = 1) →
      variationalFreeEnergy θ g p - statMechFreeEnergy θ g = θ * klDivergence p (boltzmannWeight θ g) ∧
      0 ≤ klDivergence p (boltzmannWeight θ g) ∧
      (klDivergence p (boltzmannWeight θ g) = 0 ↔ p = boltzmannWeight θ g) := by
    intro p hp hp_sum
    have hvar_eq : variationalFreeEnergy θ g p - statMechFreeEnergy θ g =
        θ * klDivergence p (boltzmannWeight θ g) := by
      unfold variationalFreeEnergy statMechFreeEnergy shannonEntropy klDivergence
      have hterm : ∀ i : Fin N,
          θ * (p i * Real.log (p i / boltzmannWeight θ g i)) =
            p i * g i + θ * (p i * Real.log (p i)) + θ * (p i * Real.log (boltzmannPartition θ g)) := by
        intro i
        have hwi := boltzmannWeight_pos hN θ g i
        rw [Real.log_div (hp i).ne' hwi.ne']
        unfold boltzmannWeight
        rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
        field_simp [hθ.ne']
        ring
      rw [Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
      ring
    -- KL >= 0 via -ln(q/p) >= 1 - q/p => p ln(p/q) >= p - q
    have hterm_ge : ∀ i : Fin N,
        p i - boltzmannWeight θ g i ≤ p i * Real.log (p i / boltzmannWeight θ g i) := by
      intro i
      have hwi := boltzmannWeight_pos hN θ g i
      have hle := Real.log_le_sub_one_of_pos (div_pos hwi (hp i))
      have hinv : Real.log (boltzmannWeight θ g i / p i) = -Real.log (p i / boltzmannWeight θ g i) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hle
      have hge : 1 - boltzmannWeight θ g i / p i ≤ Real.log (p i / boltzmannWeight θ g i) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hge (hp i).le
      refine le_trans ?_ hmul
      have hsimp : p i * (1 - boltzmannWeight θ g i / p i) = p i - boltzmannWeight θ g i := by
        field_simp [(hp i).ne']
      exact hsimp.ge
    have hkl_nonneg : 0 ≤ klDivergence p (boltzmannWeight θ g) := by
      unfold klDivergence
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm_ge i)
      rw [Finset.sum_sub_distrib, hp_sum, hWsum, sub_self] at hsum
      exact hsum
    have hkl_zero : klDivergence p (boltzmannWeight θ g) = 0 ↔ p = boltzmannWeight θ g := by
      constructor
      · intro hkl0
        have hdiff_sum :
            ∑ i : Fin N, (p i * Real.log (p i / boltzmannWeight θ g i) - (p i - boltzmannWeight θ g i)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp_sum, hWsum, sub_self, sub_zero]
          exact hkl0
        have hzero_each : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            p i * Real.log (p i / boltzmannWeight θ g i) - (p i - boltzmannWeight θ g i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hterm_ge i))).mp hdiff_sum
        funext i
        have hi := hzero_each i (Finset.mem_univ i)
        have hwi := boltzmannWeight_pos hN θ g i
        have hlog_eq : Real.log (boltzmannWeight θ g i / p i) = boltzmannWeight θ g i / p i - 1 := by
          have hinv : Real.log (boltzmannWeight θ g i / p i) = -Real.log (p i / boltzmannWeight θ g i) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv]
          have h1 : p i * Real.log (p i / boltzmannWeight θ g i) = p i - boltzmannWeight θ g i := by linarith
          field_simp [(hp i).ne']
          linarith
        have hratio_eq : boltzmannWeight θ g i / p i = 1 := by
          by_contra hne
          have hlt := Real.log_lt_sub_one_of_pos (div_pos hwi (hp i)) hne
          linarith
        have := (div_eq_one_iff_eq (hp i).ne').mp hratio_eq
        exact this.symm
      · intro hpeq
        subst hpeq
        unfold klDivergence
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [div_self (boltzmannWeight_pos hN θ g i).ne', Real.log_one, mul_zero]
    exact ⟨hvar_eq, hkl_nonneg, hkl_zero⟩
  -- Quantitative CYP 2D6 6-pose entropy bound at 300 K: R * 300 * ln 6 > 4.46 kJ/mol
  have h6pose : (446 : ℝ) / 100 < (paperGasConst * paperTempMD) * Real.log 6 := by
    have h2lo := Real.log_two_gt_d9
    have h3lo := log_three_bounds.1
    have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      have h6 : (6 : ℝ) = 2 * 3 := by norm_num
      rw [h6, Real.log_mul (by norm_num) (by norm_num)]
    rw [hlog6]
    unfold paperGasConst paperTempMD
    nlinarith
  exact ⟨hgap, ⟨hH_nonneg, hH_pos, hH_le_logN, hH_const⟩,
    ⟨by nlinarith, fun h2 => by nlinarith [hH_pos h2], hstat_le, hstat_lt, hmin_bound, hmax_bound⟩,
    hvar, h6pose⟩

/-! ### Suite 3: Fluctuation-Dissipation Variance Law & Cumulant Convexity -/

private lemma hasDerivAt_boltzmannPartitionBeta {N : ℕ} (invT : ℝ) (g : Fin N → ℝ) :
    HasDerivAt (fun b => boltzmannPartitionBeta b g)
      (-∑ j : Fin N, Real.exp (-invT * g j) * g j) invT := by
  unfold boltzmannPartitionBeta
  have hterm : ∀ j : Fin N,
      HasDerivAt (fun b : ℝ => Real.exp (-b * g j)) (Real.exp (-invT * g j) * (-g j)) invT := by
    intro j
    have hlin : HasDerivAt (fun b : ℝ => -b * g j) (-g j) invT := by
      simpa using ((hasDerivAt_id invT).neg).mul_const (g j)
    exact hlin.exp
  refine (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma hasDerivAt_cumulantLogZ {N : ℕ} (hN : 0 < N) (invT : ℝ) (g : Fin N → ℝ) :
    HasDerivAt (fun b => cumulantLogZ b g) (-weightedFreeEnergyBeta invT g) invT := by
  unfold cumulantLogZ
  have hZpos := boltzmannPartitionBeta_pos hN invT g
  have hZ := hasDerivAt_boltzmannPartitionBeta invT g
  refine (hZ.log hZpos.ne').congr_deriv ?_
  unfold weightedFreeEnergyBeta boltzmannWeightBeta
  rw [neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma hasDerivAt_weightedFreeEnergyBeta {N : ℕ} (hN : 0 < N) (invT : ℝ) (g : Fin N → ℝ) :
    HasDerivAt (fun b => weightedFreeEnergyBeta b g) (-boltzmannVarianceBeta invT g) invT := by
  have hZpos := boltzmannPartitionBeta_pos hN invT g
  have hZ := hasDerivAt_boltzmannPartitionBeta invT g
  have hNum : HasDerivAt (fun b => ∑ i : Fin N, Real.exp (-b * g i) * g i)
      (-∑ i : Fin N, Real.exp (-invT * g i) * (g i) ^ 2) invT := by
    have hterm : ∀ i : Fin N,
        HasDerivAt (fun b : ℝ => Real.exp (-b * g i) * g i)
          (-(Real.exp (-invT * g i) * (g i) ^ 2)) invT := by
      intro i
      have hlin : HasDerivAt (fun b : ℝ => -b * g i) (-g i) invT := by
        simpa using ((hasDerivAt_id invT).neg).mul_const (g i)
      refine (hlin.exp.mul_const (g i)).congr_deriv ?_
      ring
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).congr_deriv ?_
    rw [Finset.sum_neg_distrib]
  have hrew : (fun b => weightedFreeEnergyBeta b g) =
      (fun b => (∑ i : Fin N, Real.exp (-b * g i) * g i) / boltzmannPartitionBeta b g) := by
    funext b
    unfold weightedFreeEnergyBeta boltzmannWeightBeta
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hrew]
  refine (hNum.div hZ hZpos.ne').congr_deriv ?_
  set Z := boltzmannPartitionBeta invT g
  set M1 := ∑ i : Fin N, Real.exp (-invT * g i) * g i
  set M2 := ∑ i : Fin N, Real.exp (-invT * g i) * (g i) ^ 2
  have hmean : weightedFreeEnergyBeta invT g = M1 / Z := by
    unfold weightedFreeEnergyBeta boltzmannWeightBeta
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hvar : boltzmannVarianceBeta invT g = M2 / Z - (M1 / Z) ^ 2 := by
    unfold boltzmannVarianceBeta boltzmannWeightBeta
    have hexp : ∀ i : Fin N,
        Real.exp (-invT * g i) / Z * (g i - weightedFreeEnergyBeta invT g) ^ 2 =
          (Real.exp (-invT * g i) * (g i) ^ 2) / Z -
            2 * weightedFreeEnergyBeta invT g * ((Real.exp (-invT * g i) * g i) / Z) +
            (weightedFreeEnergyBeta invT g) ^ 2 * (Real.exp (-invT * g i) / Z) := fun i => by ring
    change ∑ i : Fin N, Real.exp (-invT * g i) / Z * (g i - weightedFreeEnergyBeta invT g) ^ 2 =
      M2 / Z - (M1 / Z) ^ 2
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hZZ : (∑ i : Fin N, Real.exp (-invT * g i)) / Z = 1 := div_self hZpos.ne'
    rw [hZZ, hmean]
    ring
  rw [hvar]
  field_simp [hZpos.ne']
  ring

/-- **Theorem 3 (Fluctuation-Dissipation Variance Law & Cumulant Convexity, Eqs. 2-3)**:
    For any `N > 0` and pose energies `g : Fin N -> R`, as a function of inverse thermal energy
    `invT = 1 / (R T)`:
    (1) `d(ln Z)/d(invT) = -DeltaG_weighted(invT)`;
    (2) `d(DeltaG_weighted)/d(invT) = -Var_W(g) <= 0`;
    (3) `Var_W(g) >= 0`, with strict positivity `Var_W(g) > 0` iff poses are non-degenerate
        (`exists i j, g i != g j`);
    (4) `DeltaG_weighted(invT)` is globally antitone in `invT` (cooling stabilizes the Boltzmann
        average toward the ground state);
    (5) `ln Z(invT)` is globally convex on `R` (equivalently `-DeltaG_statmech(theta)/theta` is
        globally concave in `1/theta`). -/
theorem solution_inverse_temperature_variance_and_convexity {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) :
    (∀ invT : ℝ, HasDerivAt (fun b => cumulantLogZ b g) (-weightedFreeEnergyBeta invT g) invT) ∧
    (∀ invT : ℝ, HasDerivAt (fun b => weightedFreeEnergyBeta b g) (-boltzmannVarianceBeta invT g) invT) ∧
    (∀ invT : ℝ, 0 ≤ boltzmannVarianceBeta invT g ∧
      (0 < boltzmannVarianceBeta invT g ↔ ∃ i j : Fin N, g i ≠ g j)) ∧
    Antitone (fun b => weightedFreeEnergyBeta b g) ∧
    ConvexOn ℝ Set.univ (fun b => cumulantLogZ b g) ∧
    ConcaveOn ℝ Set.univ (fun b => -cumulantLogZ b g) := by
  have hvar_nonneg : ∀ invT : ℝ, 0 ≤ boltzmannVarianceBeta invT g := by
    intro invT
    unfold boltzmannVarianceBeta
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (boltzmannWeightBeta_pos hN invT g i).le (sq_nonneg _))
  have hvar_pos_iff : ∀ invT : ℝ, 0 < boltzmannVarianceBeta invT g ↔ ∃ i j : Fin N, g i ≠ g j := by
    intro invT
    constructor
    · intro hpos
      by_contra hconst
      push Not at hconst
      have h0 : boltzmannVarianceBeta invT g = 0 := by
        have i0 : Fin N := ⟨0, hN⟩
        have hmean : weightedFreeEnergyBeta invT g = g i0 := by
          unfold weightedFreeEnergyBeta
          have hrew : ∀ i : Fin N, boltzmannWeightBeta invT g i * g i =
              boltzmannWeightBeta invT g i * g i0 := fun i => by rw [hconst i i0]
          simp_rw [hrew, ← Finset.sum_mul, boltzmannWeightBeta_sum_one hN invT g, one_mul]
        unfold boltzmannVarianceBeta
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [hconst i i0, hmean, sub_self, sq, mul_zero, mul_zero]
      linarith
    · rintro ⟨i, j, hij⟩
      have hne : g i ≠ weightedFreeEnergyBeta invT g ∨ g j ≠ weightedFreeEnergyBeta invT g := by
        by_contra hboth
        push Not at hboth
        exact hij (hboth.1.trans hboth.2.symm)
      rcases hne with hk | hk
      · have hterm_pos : 0 < boltzmannWeightBeta invT g i * (g i - weightedFreeEnergyBeta invT g) ^ 2 :=
          mul_pos (boltzmannWeightBeta_pos hN invT g i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
        have hle : boltzmannWeightBeta invT g i * (g i - weightedFreeEnergyBeta invT g) ^ 2 ≤
            boltzmannVarianceBeta invT g := by
          unfold boltzmannVarianceBeta
          exact Finset.single_le_sum
            (f := fun m : Fin N => boltzmannWeightBeta invT g m * (g m - weightedFreeEnergyBeta invT g) ^ 2)
            (fun m _ => mul_nonneg (boltzmannWeightBeta_pos hN invT g m).le (sq_nonneg _))
            (Finset.mem_univ i)
        linarith
      · have hterm_pos : 0 < boltzmannWeightBeta invT g j * (g j - weightedFreeEnergyBeta invT g) ^ 2 :=
          mul_pos (boltzmannWeightBeta_pos hN invT g j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
        have hle : boltzmannWeightBeta invT g j * (g j - weightedFreeEnergyBeta invT g) ^ 2 ≤
            boltzmannVarianceBeta invT g := by
          unfold boltzmannVarianceBeta
          exact Finset.single_le_sum
            (f := fun m : Fin N => boltzmannWeightBeta invT g m * (g m - weightedFreeEnergyBeta invT g) ^ 2)
            (fun m _ => mul_nonneg (boltzmannWeightBeta_pos hN invT g m).le (sq_nonneg _))
            (Finset.mem_univ j)
        linarith
  have hanti : Antitone (fun b => weightedFreeEnergyBeta b g) :=
    antitone_of_hasDerivAt_nonpos
      (fun b => hasDerivAt_weightedFreeEnergyBeta hN b g)
      (fun b => neg_nonpos.mpr (hvar_nonneg b))
  have hconv : ConvexOn ℝ Set.univ (fun b => cumulantLogZ b g) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (f' := fun b => -weightedFreeEnergyBeta b g)
      (f'' := fun b => boltzmannVarianceBeta b g)
    · intro b _
      exact (hasDerivAt_cumulantLogZ hN b g).continuousAt.continuousWithinAt
    · intro b _
      exact (hasDerivAt_cumulantLogZ hN b g).hasDerivWithinAt
    · intro b _
      have hd : HasDerivAt (fun x => -weightedFreeEnergyBeta x g) (boltzmannVarianceBeta b g) b := by
        refine ((hasDerivAt_weightedFreeEnergyBeta hN b g).fun_neg).congr_deriv ?_
        ring
      exact hd.hasDerivWithinAt
    · intro b _
      exact hvar_nonneg b
  have hconc : ConcaveOn ℝ Set.univ (fun b => -cumulantLogZ b g) := hconv.neg
  exact ⟨fun b => hasDerivAt_cumulantLogZ hN b g,
    fun b => hasDerivAt_weightedFreeEnergyBeta hN b g,
    fun b => ⟨hvar_nonneg b, hvar_pos_iff b⟩,
    hanti, hconv, hconc⟩

/-! ### Suite 4: Expanded Eq. (3) Equivalence, Hellmann-Feynman vs. Covariance Gradient & OLS -/

private lemma hasDerivAt_boltzmannPartition_linear {N : ℕ} (θ : ℝ)
    (u v : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun s => boltzmannPartition θ (fun i => s * u i + v i))
      (-(1 / θ) * ∑ i : Fin N, Real.exp (-(t * u i + v i) / θ) * u i) t := by
  unfold boltzmannPartition
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ => Real.exp (-(s * u i + v i) / θ))
        (Real.exp (-(t * u i + v i) / θ) * (-u i / θ)) t := by
    intro i
    have hlin : HasDerivAt (fun s : ℝ => -(s * u i + v i) / θ) (-u i / θ) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * u i + v i) (u i) t := by
        simpa using ((hasDerivAt_id t).mul_const (u i)).add_const (v i)
      simpa using h1.neg.div_const θ
    exact hlin.exp
  refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma hasDerivAt_statMech_linear {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    (u v : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun s => statMechFreeEnergy θ (fun i => s * u i + v i))
      (boltzmannMean θ (fun i => t * u i + v i) u) t := by
  unfold statMechFreeEnergy
  have hZpos := boltzmannPartition_pos hN θ (fun i => t * u i + v i)
  have hZ := hasDerivAt_boltzmannPartition_linear θ u v t
  refine ((hZ.log hZpos.ne').const_mul (-θ)).congr_deriv ?_
  unfold boltzmannMean boltzmannWeight
  rw [show (∑ i : Fin N, Real.exp (-(t * u i + v i) / θ) / boltzmannPartition θ (fun j => t * u j + v j) * u i) =
      (∑ i : Fin N, Real.exp (-(t * u i + v i) / θ) * u i) / boltzmannPartition θ (fun j => t * u j + v j) by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)]
  field_simp [hθ.ne', hZpos.ne']

private lemma hasDerivAt_weighted_linear {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    (u v : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun s => weightedFreeEnergy θ (fun i => s * u i + v i))
      (boltzmannMean θ (fun i => t * u i + v i) u -
        (1 / θ) * boltzmannCov θ (fun i => t * u i + v i) u (fun i => t * u i + v i)) t := by
  set g : Fin N → ℝ := fun i => t * u i + v i
  have hZpos := boltzmannPartition_pos hN θ g
  have hZ := hasDerivAt_boltzmannPartition_linear θ u v t
  have hNum : HasDerivAt (fun s => ∑ i : Fin N, Real.exp (-(s * u i + v i) / θ) * (s * u i + v i))
      (∑ i : Fin N, Real.exp (-g i / θ) * (u i - (1 / θ) * u i * g i)) t := by
    have hterm : ∀ i : Fin N,
        HasDerivAt (fun s : ℝ => Real.exp (-(s * u i + v i) / θ) * (s * u i + v i))
          (Real.exp (-g i / θ) * (u i - (1 / θ) * u i * g i)) t := by
      intro i
      have hlin : HasDerivAt (fun s : ℝ => s * u i + v i) (u i) t := by
        simpa using ((hasDerivAt_id t).mul_const (u i)).add_const (v i)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s * u i + v i) / θ))
          (Real.exp (-g i / θ) * (-u i / θ)) t := by
        have harg : HasDerivAt (fun s : ℝ => -(s * u i + v i) / θ) (-u i / θ) t := by
          simpa using hlin.neg.div_const θ
        exact harg.exp
      refine (hexp.mul hlin).congr_deriv ?_
      change Real.exp (-g i / θ) * (-u i / θ) * g i + Real.exp (-g i / θ) * u i =
        Real.exp (-g i / θ) * (u i - 1 / θ * u i * g i)
      ring
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have hrew : (fun s => weightedFreeEnergy θ (fun i => s * u i + v i)) =
      (fun s => (∑ i : Fin N, Real.exp (-(s * u i + v i) / θ) * (s * u i + v i)) /
        boltzmannPartition θ (fun i => s * u i + v i)) := by
    funext s
    unfold weightedFreeEnergy boltzmannWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hrew]
  refine (hNum.div hZ hZpos.ne').congr_deriv ?_
  set Z := boltzmannPartition θ g
  set Su := ∑ i : Fin N, Real.exp (-g i / θ) * u i
  set Sg := ∑ i : Fin N, Real.exp (-g i / θ) * g i
  set Sug := ∑ i : Fin N, Real.exp (-g i / θ) * (u i * g i)
  have hmean_u : boltzmannMean θ g u = Su / Z := by
    unfold boltzmannMean boltzmannWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hmean_g : boltzmannMean θ g g = Sg / Z := by
    unfold boltzmannMean boltzmannWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hcov : boltzmannCov θ g u g = Sug / Z - (Su / Z) * (Sg / Z) := by
    unfold boltzmannCov boltzmannWeight
    have hexp : ∀ i : Fin N,
        Real.exp (-g i / θ) / Z * (u i - boltzmannMean θ g u) * (g i - boltzmannMean θ g g) =
          (Real.exp (-g i / θ) * (u i * g i)) / Z -
            boltzmannMean θ g g * ((Real.exp (-g i / θ) * u i) / Z) -
            boltzmannMean θ g u * ((Real.exp (-g i / θ) * g i) / Z) +
            boltzmannMean θ g u * boltzmannMean θ g g * (Real.exp (-g i / θ) / Z) := fun i => by ring
    change ∑ i : Fin N, Real.exp (-g i / θ) / Z * (u i - boltzmannMean θ g u) * (g i - boltzmannMean θ g g) =
      Sug / Z - (Su / Z) * (Sg / Z)
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hZZ : (∑ i : Fin N, Real.exp (-g i / θ)) / Z = 1 := div_self hZpos.ne'
    rw [hZZ, hmean_u, hmean_g]
    ring
  have hNum_split : ∑ i : Fin N, Real.exp (-g i / θ) * (u i - 1 / θ * u i * g i) =
      Su - (1 / θ) * Sug := by
    have h1 : ∀ i : Fin N, Real.exp (-g i / θ) * (u i - 1 / θ * u i * g i) =
        Real.exp (-g i / θ) * u i - (1 / θ) * (Real.exp (-g i / θ) * (u i * g i)) := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  change ((∑ i : Fin N, Real.exp (-g i / θ) * (u i - 1 / θ * u i * g i)) * Z -
      Sg * (-(1 / θ) * Su)) / Z ^ 2 =
    boltzmannMean θ g u - 1 / θ * boltzmannCov θ g u g
  rw [hNum_split, hmean_u, hcov]
  field_simp [hθ.ne', hZpos.ne']
  ring

/-- **Theorem 4 (Expanded Eq. 3 Equivalence, Hellmann-Feynman vs. Covariance Gradient & OLS)**:
    (1) Exact algebraic equivalence `expandedWeightedLIE p theta dVvdW dVel = weightedFreeEnergy`;
    (2) Exact LIE offset `gamma` invariance of weights and `+gamma` translation of both
        `expandedWeightedLIE` and `statMechFreeEnergy`;
    (3) Exact Hellmann-Feynman envelope derivatives of `statMechFreeEnergy` (`<DeltaV_vdW>_W` and
        `<DeltaV_el>_W`) contrasted with Eq. (3)'s covariance-corrected derivatives
        `<DeltaV>_W - (1/theta) Cov_W(DeltaV, DeltaG)`, explaining why frozen-weight ALS fixed
        points of Section 2.1 Step 5 are not in general stationary points of full nonlinear SSE;
    (4) Exact fixed-weight OLS global optimality & uniqueness whenever `gramDet x y > 0`;
    (5) Concrete 2-pose CYP 2D6 witness (`witnessTwoPoseVdW`, `witnessTwoPoseEl`) proving strict
        stabilization below the unweighted pose mean `-40.5 kJ/mol` and strict failure of linear
        scaling (`expandedWeightedLIE (2 alpha, 0, 0) < 2 * expandedWeightedLIE (alpha, 0, 0)`)
        for every `alpha > 0`. -/
theorem solution_expanded_lie_coupling_and_als_gradient :
    (∀ {N : ℕ} (_hN : 0 < N) (p : LIEParams) (θ : ℝ) (dVvdW dVel : Fin N → ℝ),
      expandedWeightedLIE p θ dVvdW dVel = weightedFreeEnergy θ (liePoseEnergies p dVvdW dVel)) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (p : LIEParams) (θ : ℝ) (dVvdW dVel : Fin N → ℝ),
      0 < θ →
      (∀ i, boltzmannWeight θ (liePoseEnergies p dVvdW dVel) i =
        boltzmannWeight θ (liePoseEnergies ⟨p.α, p.β, 0⟩ dVvdW dVel) i) ∧
      expandedWeightedLIE p θ dVvdW dVel =
        expandedWeightedLIE ⟨p.α, p.β, 0⟩ θ dVvdW dVel + p.γ ∧
      statMechFreeEnergy θ (liePoseEnergies p dVvdW dVel) =
        statMechFreeEnergy θ (liePoseEnergies ⟨p.α, p.β, 0⟩ dVvdW dVel) + p.γ) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (p : LIEParams) {θ : ℝ} (_hθ : 0 < θ) (dVvdW dVel : Fin N → ℝ),
      let g := liePoseEnergies p dVvdW dVel
      HasDerivAt (fun a => statMechFreeEnergy θ (liePoseEnergies ⟨a, p.β, p.γ⟩ dVvdW dVel))
        (boltzmannMean θ g dVvdW) p.α ∧
      HasDerivAt (fun b => statMechFreeEnergy θ (liePoseEnergies ⟨p.α, b, p.γ⟩ dVvdW dVel))
        (boltzmannMean θ g dVel) p.β ∧
      HasDerivAt (fun a => expandedWeightedLIE ⟨a, p.β, p.γ⟩ θ dVvdW dVel)
        (boltzmannMean θ g dVvdW - (1 / θ) * boltzmannCov θ g dVvdW g) p.α ∧
      HasDerivAt (fun b => expandedWeightedLIE ⟨p.α, b, p.γ⟩ θ dVvdW dVel)
        (boltzmannMean θ g dVel - (1 / θ) * boltzmannCov θ g dVel g) p.β) ∧
    (∀ {M : ℕ} (x y z : Fin M → ℝ), 0 < gramDet x y →
      ∀ α β : ℝ,
        fixedWeightSSE x y z (olsAlpha x y z) (olsBeta x y z) ≤ fixedWeightSSE x y z α β ∧
        (fixedWeightSSE x y z α β = fixedWeightSSE x y z (olsAlpha x y z) (olsBeta x y z) ↔
          α = olsAlpha x y z ∧ β = olsBeta x y z)) ∧
    (expandedWeightedLIE witnessPaperParams (paperGasConst * paperTempMD)
        witnessTwoPoseVdW witnessTwoPoseEl < -81 / 2 ∧
      ∀ α : ℝ, 0 < α →
        expandedWeightedLIE ⟨2 * α, 0, 0⟩ (paperGasConst * paperTempMD)
            witnessTwoPoseVdW witnessTwoPoseEl <
          2 * expandedWeightedLIE ⟨α, 0, 0⟩ (paperGasConst * paperTempMD)
            witnessTwoPoseVdW witnessTwoPoseEl) := by
  have heq3 : ∀ {N : ℕ} (hN : 0 < N) (p : LIEParams) (θ : ℝ) (dVvdW dVel : Fin N → ℝ),
      expandedWeightedLIE p θ dVvdW dVel = weightedFreeEnergy θ (liePoseEnergies p dVvdW dVel) := by
    intro N hN p θ dVvdW dVel
    unfold expandedWeightedLIE weightedFreeEnergy liePoseEnergies lieSinglePose
    dsimp only
    have hWsum := boltzmannWeight_sum_one hN θ (fun i => p.α * dVvdW i + p.β * dVel i + p.γ)
    rw [Finset.mul_sum, Finset.mul_sum]
    calc (∑ i : Fin N, p.α * (boltzmannWeight θ (fun j => p.α * dVvdW j + p.β * dVel j + p.γ) i * dVvdW i)) +
            (∑ i : Fin N, p.β * (boltzmannWeight θ (fun j => p.α * dVvdW j + p.β * dVel j + p.γ) i * dVel i)) +
            p.γ
        = (∑ i : Fin N, p.α * (boltzmannWeight θ (fun j => p.α * dVvdW j + p.β * dVel j + p.γ) i * dVvdW i)) +
            (∑ i : Fin N, p.β * (boltzmannWeight θ (fun j => p.α * dVvdW j + p.β * dVel j + p.γ) i * dVel i)) +
            (∑ i : Fin N, boltzmannWeight θ (fun j => p.α * dVvdW j + p.β * dVel j + p.γ) i * p.γ) := by
          rw [← Finset.sum_mul, hWsum, one_mul]
      _ = ∑ i : Fin N, boltzmannWeight θ (fun j => p.α * dVvdW j + p.β * dVel j + p.γ) i *
            (p.α * dVvdW i + p.β * dVel i + p.γ) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨heq3, ?_, ?_, ?_, ?_⟩
  · -- Offset gamma invariance and translation
    intro N hN p θ dVvdW dVel hθ
    have hg_eq : liePoseEnergies p dVvdW dVel =
        fun j => liePoseEnergies ⟨p.α, p.β, 0⟩ dVvdW dVel j + p.γ := by
      funext j; unfold liePoseEnergies lieSinglePose; ring
    have hW : ∀ i, boltzmannWeight θ (liePoseEnergies p dVvdW dVel) i =
        boltzmannWeight θ (liePoseEnergies ⟨p.α, p.β, 0⟩ dVvdW dVel) i := by
      intro i
      rw [hg_eq]
      exact boltzmannWeight_shift θ _ p.γ i
    refine ⟨hW, ?_, ?_⟩
    · unfold expandedWeightedLIE
      simp_rw [hW]
      ring
    · unfold statMechFreeEnergy
      have hZeq : boltzmannPartition θ (liePoseEnergies p dVvdW dVel) =
          Real.exp (-p.γ / θ) * boltzmannPartition θ (liePoseEnergies ⟨p.α, p.β, 0⟩ dVvdW dVel) := by
        unfold boltzmannPartition
        rw [hg_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Real.exp_add]; congr 1; ring
      have hZ0pos := boltzmannPartition_pos hN θ (liePoseEnergies ⟨p.α, p.β, 0⟩ dVvdW dVel)
      rw [hZeq, Real.log_mul (Real.exp_pos _).ne' hZ0pos.ne', Real.log_exp]
      field_simp [hθ.ne']
      ring
  · -- Hellmann-Feynman vs. covariance-corrected derivatives
    intro N hN p θ hθ dVvdW dVel
    dsimp only
    have hrew_a : ∀ a, liePoseEnergies ⟨a, p.β, p.γ⟩ dVvdW dVel =
        fun i => a * dVvdW i + (p.β * dVel i + p.γ) := by
      intro a; funext i; unfold liePoseEnergies lieSinglePose; ring
    have hrew_b : ∀ b, liePoseEnergies ⟨p.α, b, p.γ⟩ dVvdW dVel =
        fun i => b * dVel i + (p.α * dVvdW i + p.γ) := by
      intro b; funext i; unfold liePoseEnergies lieSinglePose; ring
    have hg_a : (fun i => p.α * dVvdW i + (p.β * dVel i + p.γ)) = liePoseEnergies p dVvdW dVel := by
      funext i; unfold liePoseEnergies lieSinglePose; ring
    have hg_b : (fun i => p.β * dVel i + (p.α * dVvdW i + p.γ)) = liePoseEnergies p dVvdW dVel := by
      funext i; unfold liePoseEnergies lieSinglePose; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp_rw [hrew_a]
      simpa [hg_a] using hasDerivAt_statMech_linear hN hθ dVvdW (fun i => p.β * dVel i + p.γ) p.α
    · simp_rw [hrew_b]
      simpa [hg_b] using hasDerivAt_statMech_linear hN hθ dVel (fun i => p.α * dVvdW i + p.γ) p.β
    · have hf : (fun a => expandedWeightedLIE ⟨a, p.β, p.γ⟩ θ dVvdW dVel) =
          (fun a => weightedFreeEnergy θ (fun i => a * dVvdW i + (p.β * dVel i + p.γ))) := by
        funext a; rw [heq3 hN ⟨a, p.β, p.γ⟩ θ dVvdW dVel, hrew_a a]
      rw [hf]
      simpa [hg_a] using hasDerivAt_weighted_linear hN hθ dVvdW (fun i => p.β * dVel i + p.γ) p.α
    · have hf : (fun b => expandedWeightedLIE ⟨p.α, b, p.γ⟩ θ dVvdW dVel) =
          (fun b => weightedFreeEnergy θ (fun i => b * dVel i + (p.α * dVvdW i + p.γ))) := by
        funext b; rw [heq3 hN ⟨p.α, b, p.γ⟩ θ dVvdW dVel, hrew_b b]
      rw [hf]
      simpa [hg_b] using hasDerivAt_weighted_linear hN hθ dVel (fun i => p.α * dVvdW i + p.γ) p.β
  · -- Fixed-weight OLS uniqueness under gramDet > 0
    intro M x y z hdet α β
    set a0 := olsAlpha x y z
    set b0 := olsBeta x y z
    set Sxx := ∑ m : Fin M, (x m) ^ 2
    set Syy := ∑ m : Fin M, (y m) ^ 2
    set Sxy := ∑ m : Fin M, x m * y m
    set Sxz := ∑ m : Fin M, x m * z m
    set Syz := ∑ m : Fin M, y m * z m
    have hdet_eq : gramDet x y = Sxx * Syy - Sxy ^ 2 := rfl
    have hSxx_pos : 0 < Sxx := by
      have hSxx_nn : 0 ≤ Sxx := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      have hSyy_nn : 0 ≤ Syy := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      nlinarith [sq_nonneg Sxy]
    have hnorm1 : a0 * Sxx + b0 * Sxy = Sxz := by
      show olsAlpha x y z * Sxx + olsBeta x y z * Sxy = Sxz
      unfold olsAlpha olsBeta
      change ((Syy * Sxz - Sxy * Syz) / gramDet x y) * Sxx +
        ((Sxx * Syz - Sxy * Sxz) / gramDet x y) * Sxy = Sxz
      calc ((Syy * Sxz - Sxy * Syz) / gramDet x y) * Sxx +
              ((Sxx * Syz - Sxy * Sxz) / gramDet x y) * Sxy
          = (Sxz * (Sxx * Syy - Sxy ^ 2)) / gramDet x y := by ring
        _ = (Sxz * gramDet x y) / gramDet x y := by rw [← hdet_eq]
        _ = Sxz := mul_div_cancel_right₀ Sxz hdet.ne'
    have hnorm2 : a0 * Sxy + b0 * Syy = Syz := by
      show olsAlpha x y z * Sxy + olsBeta x y z * Syy = Syz
      unfold olsAlpha olsBeta
      change ((Syy * Sxz - Sxy * Syz) / gramDet x y) * Sxy +
        ((Sxx * Syz - Sxy * Sxz) / gramDet x y) * Syy = Syz
      calc ((Syy * Sxz - Sxy * Syz) / gramDet x y) * Sxy +
              ((Sxx * Syz - Sxy * Sxz) / gramDet x y) * Syy
          = (Syz * (Sxx * Syy - Sxy ^ 2)) / gramDet x y := by ring
        _ = (Syz * gramDet x y) / gramDet x y := by rw [← hdet_eq]
        _ = Syz := mul_div_cancel_right₀ Syz hdet.ne'
    -- Exact Pythagorean decomposition: SSE(a, b) = SSE(a0, b0) + Q(a - a0, b - b0)
    have hpyth : fixedWeightSSE x y z α β - fixedWeightSSE x y z a0 b0 =
        Sxx * (α - a0) ^ 2 + 2 * Sxy * (α - a0) * (β - b0) + Syy * (β - b0) ^ 2 := by
      unfold fixedWeightSSE
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ m : Fin M,
          (α * x m + β * y m - z m) ^ 2 - (a0 * x m + b0 * y m - z m) ^ 2 =
            ((α - a0) ^ 2 + 2 * (α - a0) * a0) * (x m) ^ 2 +
            (2 * (α - a0) * (β - b0) + 2 * (α - a0) * b0 + 2 * (β - b0) * a0) * (x m * y m) +
            ((β - b0) ^ 2 + 2 * (β - b0) * b0) * (y m) ^ 2 -
            (2 * (α - a0)) * (x m * z m) -
            (2 * (β - b0)) * (y m * z m) := fun m => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      change ((α - a0) ^ 2 + 2 * (α - a0) * a0) * Sxx +
          (2 * (α - a0) * (β - b0) + 2 * (α - a0) * b0 + 2 * (β - b0) * a0) * Sxy +
          ((β - b0) ^ 2 + 2 * (β - b0) * b0) * Syy -
          2 * (α - a0) * Sxz - 2 * (β - b0) * Syz =
        Sxx * (α - a0) ^ 2 + 2 * Sxy * (α - a0) * (β - b0) + Syy * (β - b0) ^ 2
      rw [← hnorm1, ← hnorm2]
      ring
    have hquad_eq : Sxx * (α - a0) ^ 2 + 2 * Sxy * (α - a0) * (β - b0) + Syy * (β - b0) ^ 2 =
        (Sxx * (α - a0) + Sxy * (β - b0)) ^ 2 / Sxx + (gramDet x y / Sxx) * (β - b0) ^ 2 := by
      rw [hdet_eq]
      field_simp [hSxx_pos.ne']
      ring
    have hquad_nn : 0 ≤ Sxx * (α - a0) ^ 2 + 2 * Sxy * (α - a0) * (β - b0) + Syy * (β - b0) ^ 2 := by
      rw [hquad_eq]
      positivity
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have hq0 : (Sxx * (α - a0) + Sxy * (β - b0)) ^ 2 / Sxx +
          (gramDet x y / Sxx) * (β - b0) ^ 2 = 0 := by linarith
      have ht1_nn : 0 ≤ (Sxx * (α - a0) + Sxy * (β - b0)) ^ 2 / Sxx := by positivity
      have ht2_nn : 0 ≤ (gramDet x y / Sxx) * (β - b0) ^ 2 := by positivity
      have ht2_0 : (gramDet x y / Sxx) * (β - b0) ^ 2 = 0 := by linarith
      have hcoeff_pos : 0 < gramDet x y / Sxx := div_pos hdet hSxx_pos
      have hdb0 : β - b0 = 0 := by
        have hsq0 : (β - b0) ^ 2 = 0 := (mul_eq_zero.mp ht2_0).resolve_left hcoeff_pos.ne'
        exact sq_eq_zero_iff.mp hsq0
      have ht1_0 : (Sxx * (α - a0) + Sxy * (β - b0)) ^ 2 / Sxx = 0 := by linarith
      have hnum0 : Sxx * (α - a0) + Sxy * (β - b0) = 0 :=
        sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ht1_0).resolve_right hSxx_pos.ne')
      rw [hdb0, mul_zero, add_zero] at hnum0
      have hda0 : α - a0 = 0 := (mul_eq_zero.mp hnum0).resolve_left hSxx_pos.ne'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  · -- Concrete 2-pose CYP 2D6 non-linearity witness
    set θ := paperGasConst * paperTempMD
    have hθ_pos : 0 < θ := by unfold θ paperGasConst paperTempMD; norm_num
    constructor
    · rw [heq3 (by decide) witnessPaperParams θ witnessTwoPoseVdW witnessTwoPoseEl]
      unfold weightedFreeEnergy boltzmannWeight boltzmannPartition
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hg0 : liePoseEnergies witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl 0 = -191 / 5 := by
        unfold liePoseEnergies lieSinglePose witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl
        norm_num
      have hg1 : liePoseEnergies witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl 1 = -214 / 5 := by
        unfold liePoseEnergies lieSinglePose witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl
        norm_num
      rw [hg0, hg1]
      set e0 := Real.exp (-(-191 / 5) / θ)
      set e1 := Real.exp (-(-214 / 5) / θ)
      have he_lt : e0 < e1 := by
        apply Real.exp_lt_exp.mpr
        exact div_lt_div_of_pos_right (by norm_num) hθ_pos
      have hden_pos : 0 < e0 + e1 := add_pos (Real.exp_pos _) (Real.exp_pos _)
      have hfrac : e0 / (e0 + e1) * (-191 / 5) + e1 / (e0 + e1) * (-214 / 5) + 81 / 2 =
          (23 / 10) * (e0 - e1) / (e0 + e1) := by
        field_simp [hden_pos.ne']
        ring
      have hneg : (23 / 10 : ℝ) * (e0 - e1) / (e0 + e1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hden_pos
      linarith
    · intro α hα
      rw [heq3 (by decide) ⟨2 * α, 0, 0⟩ θ witnessTwoPoseVdW witnessTwoPoseEl,
        heq3 (by decide) ⟨α, 0, 0⟩ θ witnessTwoPoseVdW witnessTwoPoseEl]
      unfold weightedFreeEnergy boltzmannWeight boltzmannPartition
      simp only [Fin.sum_univ_two, liePoseEnergies, lieSinglePose, witnessTwoPoseVdW,
        witnessTwoPoseEl, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero]
      set r := Real.exp (30 * α / θ)
      have hr_gt1 : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
      have hr_pos : 0 < r := by linarith
      have hscale1 : ∀ (c : ℝ),
          Real.exp (-(c * (-160)) / θ) / (Real.exp (-(c * (-160)) / θ) + Real.exp (-(c * (-190)) / θ)) *
              (c * (-160)) +
            Real.exp (-(c * (-190)) / θ) / (Real.exp (-(c * (-160)) / θ) + Real.exp (-(c * (-190)) / θ)) *
              (c * (-190)) =
            c * (-160 - 30 * Real.exp (30 * c / θ) / (1 + Real.exp (30 * c / θ))) := by
        intro c
        have hrel : Real.exp (-(c * (-190)) / θ) = Real.exp (-(c * (-160)) / θ) * Real.exp (30 * c / θ) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hrel]
        have hepos : 0 < Real.exp (-(c * (-160)) / θ) := Real.exp_pos _
        have h1pos : 0 < 1 + Real.exp (30 * c / θ) := by positivity
        field_simp [hepos.ne', h1pos.ne']
        ring
      rw [hscale1 (2 * α), hscale1 α]
      have hr2 : Real.exp (30 * (2 * α) / θ) = r ^ 2 := by
        unfold r
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hr2]
      have h1r : 0 < 1 + r := by linarith
      have h1r2 : 0 < 1 + r ^ 2 := by positivity
      have hdiff :
          2 * α * (-160 - 30 * r ^ 2 / (1 + r ^ 2)) - 2 * (α * (-160 - 30 * r / (1 + r))) =
            -60 * α * r * (r - 1) / ((1 + r) * (1 + r ^ 2)) := by
        field_simp [h1r.ne', h1r2.ne']
        ring
      have hneg : -60 * α * r * (r - 1) / ((1 + r) * (1 + r ^ 2)) < 0 := by
        apply div_neg_of_neg_of_pos
        · have hrm1 : 0 < r - 1 := by linarith
          have hpos_prod : 0 < 60 * α * r * (r - 1) := by positivity
          linarith
        · positivity
      linarith

/-! ### Suite 5: Cheng-Prusoff Competitive Inhibition, Naive-IC50 Bias & 300 K vs. 310 K Shift -/

/-- **Theorem 5 (Cheng-Prusoff Competitive Inhibition, Naive-IC50 Bias & Assay-vs-MD Shift, Eq. 4)**:
    For positive gas constant `R`, temperature `T`, `IC_50`, `[S]`, and `K_m`:
    (1) Positivity `0 < K_i < IC_50`, strict monotonicity of `DeltaG_exp` (increasing in `IC_50`
        and `K_m`, decreasing in `[S]`);
    (2) Exact naive-`IC_50` bias `DeltaG_naive - DeltaG_exp = R T ln(1 + [S]/K_m) > 0`, evaluated
        sharply for Vosmeer et al.'s AMMC CYP 2D6 assay (`1 + [S]/K_m = 4`):
        `3.45 < R * 300 * ln 4 < 3.47` and `3.57 < R * 310 * ln 4 < 3.58 kJ/mol`;
    (3) Exact `K_i` fold-change identity `DeltaG(c * IC_50) - DeltaG(IC_50) = R T ln c`, proving
        one order of magnitude (`c = 10`) is `< 5.75 kJ/mol` at `300 K` and `< 5.94 kJ/mol` at
        `310 K`—strictly smaller than Section 3.1's `SDEP = 7.0 kJ/mol`;
    (4) Exact assay-vs-MD temperature shift `R (T_exp - T_md) ln K_i`, proving a `<-1.55 kJ/mol`
        shift on Ligand 6 (`0.03 uM`) between `300 K` MD and `310 K` Tables 1-2. -/
theorem solution_cheng_prusoff_and_assay_bias :
    (∀ {R T ic50 S Km : ℝ}, 0 < R → 0 < T → 0 < ic50 → 0 < S → 0 < Km →
      0 < chengPrusoffKi ic50 S Km ∧
      chengPrusoffKi ic50 S Km < ic50 ∧
      naiveIC50DeltaG R T ic50 - chengPrusoffDeltaG R T ic50 S Km = R * T * Real.log (1 + S / Km) ∧
      0 < R * T * Real.log (1 + S / Km)) ∧
    (∀ {R T ic50₁ ic50₂ S Km : ℝ}, 0 < R → 0 < T → 0 < ic50₁ → ic50₁ < ic50₂ → 0 < S → 0 < Km →
      chengPrusoffDeltaG R T ic50₁ S Km < chengPrusoffDeltaG R T ic50₂ S Km) ∧
    (∀ {R T ic50 S₁ S₂ Km : ℝ}, 0 < R → 0 < T → 0 < ic50 → 0 < S₁ → S₁ < S₂ → 0 < Km →
      chengPrusoffDeltaG R T ic50 S₂ Km < chengPrusoffDeltaG R T ic50 S₁ Km) ∧
    (∀ {R T ic50 S Km₁ Km₂ : ℝ}, 0 < R → 0 < T → 0 < ic50 → 0 < S → 0 < Km₁ → Km₁ < Km₂ →
      chengPrusoffDeltaG R T ic50 S Km₁ < chengPrusoffDeltaG R T ic50 S Km₂) ∧
    (∀ {R T ic50 S Km c : ℝ}, 0 < ic50 → 0 < S → 0 < Km → 0 < c →
      chengPrusoffDeltaG R T (c * ic50) S Km - chengPrusoffDeltaG R T ic50 S Km = R * T * Real.log c) ∧
    ((345 : ℝ) / 100 < paperGasConst * paperTempMD * Real.log (1 + paperSubConc / paperKm) ∧
      paperGasConst * paperTempMD * Real.log (1 + paperSubConc / paperKm) < 347 / 100 ∧
      (357 : ℝ) / 100 < paperGasConst * paperTempExp * Real.log (1 + paperSubConc / paperKm) ∧
      paperGasConst * paperTempExp * Real.log (1 + paperSubConc / paperKm) < 358 / 100 ∧
      paperGasConst * paperTempMD * Real.log 10 < 575 / 100 ∧
      paperGasConst * paperTempExp * Real.log 10 < 594 / 100) ∧
    (∀ {R T₁ T₂ ic50 S Km : ℝ},
      chengPrusoffDeltaG R T₂ ic50 S Km - chengPrusoffDeltaG R T₁ ic50 S Km =
        R * (T₂ - T₁) * Real.log (chengPrusoffKi ic50 S Km)) ∧
    (chengPrusoffDeltaG paperGasConst paperTempExp witnessLig6IC50 paperSubConc paperKm -
        chengPrusoffDeltaG paperGasConst paperTempMD witnessLig6IC50 paperSubConc paperKm < -155 / 100) := by
  have hlog4 : Real.log (1 + paperSubConc / paperKm) = 2 * Real.log 2 := by
    have h4 : 1 + paperSubConc / paperKm = (2 : ℝ) ^ 2 := by
      unfold paperSubConc paperKm; norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    have h10 : (10 : ℝ) = 2 * 5 := by norm_num
    rw [h10, Real.log_mul (by norm_num) (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R T ic50 S Km hR hT hic hS hKm
    have hden_gt1 : 1 < 1 + S / Km := by linarith [div_pos hS hKm]
    have hden_pos : 0 < 1 + S / Km := by linarith
    refine ⟨div_pos hic hden_pos, (div_lt_iff₀ hden_pos).mpr (by nlinarith), ?_,
      mul_pos (mul_pos hR hT) (Real.log_pos hden_gt1)⟩
    unfold naiveIC50DeltaG chengPrusoffDeltaG chengPrusoffKi
    rw [Real.log_div hic.ne' hden_pos.ne']
    ring
  · intro R T ic50₁ ic50₂ S Km hR hT hic₁ hlt hS hKm
    have hden_pos : 0 < 1 + S / Km := by positivity
    unfold chengPrusoffDeltaG chengPrusoffKi
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos hic₁ hden_pos) (div_lt_div_of_pos_right hlt hden_pos))
      (mul_pos hR hT)
  · intro R T ic50 S₁ S₂ Km hR hT hic hS₁ hlt hKm
    have hd1 : 0 < 1 + S₁ / Km := by positivity
    have hd2 : 1 + S₁ / Km < 1 + S₂ / Km := by linarith [div_lt_div_of_pos_right hlt hKm]
    unfold chengPrusoffDeltaG chengPrusoffKi
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos hic (by linarith)) (div_lt_div_of_pos_left hic hd1 hd2))
      (mul_pos hR hT)
  · intro R T ic50 S Km₁ Km₂ hR hT hic hS hKm₁ hlt
    have hKm₂ : 0 < Km₂ := lt_trans hKm₁ hlt
    have hd2 : 0 < 1 + S / Km₂ := by positivity
    have hd1 : 1 + S / Km₂ < 1 + S / Km₁ := by linarith [div_lt_div_of_pos_left hS hKm₁ hlt]
    unfold chengPrusoffDeltaG chengPrusoffKi
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos hic (by linarith)) (div_lt_div_of_pos_left hic hd2 hd1))
      (mul_pos hR hT)
  · intro R T ic50 S Km c hic hS hKm hc
    have hden_pos : 0 < 1 + S / Km := by positivity
    unfold chengPrusoffDeltaG chengPrusoffKi
    rw [mul_div_assoc, Real.log_mul hc.ne' (div_pos hic hden_pos).ne']
    ring
  · have h2lo := Real.log_two_gt_d9
    have h2hi := Real.log_two_lt_d9
    have h5hi := log_five_bounds.2
    rw [hlog4, hlog10]
    unfold paperGasConst paperTempMD paperTempExp
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro R T₁ T₂ ic50 S Km
    unfold chengPrusoffDeltaG
    ring
  · have hshift :
        chengPrusoffDeltaG paperGasConst paperTempExp witnessLig6IC50 paperSubConc paperKm -
          chengPrusoffDeltaG paperGasConst paperTempMD witnessLig6IC50 paperSubConc paperKm =
          paperGasConst * (paperTempExp - paperTempMD) *
            Real.log (chengPrusoffKi witnessLig6IC50 paperSubConc paperKm) := by
      unfold chengPrusoffDeltaG; ring
    rw [hshift]
    have hki : chengPrusoffKi witnessLig6IC50 paperSubConc paperKm = 3 / (2 ^ 10 * 5 ^ 8 : ℝ) := by
      unfold chengPrusoffKi witnessLig6IC50 paperSubConc paperKm; norm_num
    rw [hki, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    have h2lo := Real.log_two_gt_d9
    have h3hi := log_three_bounds.2
    have h5lo := log_five_bounds.1
    unfold paperGasConst paperTempExp paperTempMD
    norm_num at *
    nlinarith

/-! ### Suite 6: Verbatim Published Errata 1 & 2 (Index Collision & `k_B T` Avogadro Collapse) -/

/-- **Theorem 6 (Published Errata 1 & 2 — Eq. 2 Index Collision & Molar `k_B T` Collapse)**:
    (1) **Published Erratum 1 (Eq. 2 dummy-index collision `sum_i^N` & omitted `= 1`)**:
        Under the literal tail-sum interpretation `literalTailWeight`, the final weight equals `1`
        identically for every energy vector `g`, and for degenerate poses `g = const` the weights
        sum to the exact harmonic number `H_N = sum_{k=0}^{N-1} 1/(k+1) >= 3/2 > 1` for every
        `N >= 2` (and `H_6 = 49/20 = 2.45` for the 6-pose CYP 2D6 ensemble), strictly violating
        probability normalization.
    (2) **Published Erratum 2 (Molar `kJ/mol` vs. single-molecule `k_B T` mismatch between Eq. 2
        and Eq. 4)**:
        Dividing molar energies by `k_B T = R T / N_A` rescales pose energies by Avogadro's factor
        `N_A`, multiplying every suboptimal weight ratio `W_k / W_{i0}` by
        `exp(-(N_A - 1)(g_k - g_{i0})/(R T))` and forcing `W_k <= exp(-N_A delta / (R T)) -> 0`
        as `N_A -> +infty`, collapsing multi-pose Boltzmann averaging into a degenerate indicator. -/
theorem solution_errata_index_collision_and_molar_scale :
    (∀ {N : ℕ} (hN : 0 < N) (θ : ℝ) (g : Fin N → ℝ),
      literalTailWeight θ g ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 1) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (θ c : ℝ),
      ∑ i : Fin N, literalTailWeight θ (fun _ => c) i =
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) ∧
    (∀ {N : ℕ} (_hN : 2 ≤ N) (θ c : ℝ),
      (3 : ℝ) / 2 ≤ ∑ i : Fin N, literalTailWeight θ (fun _ => c) i) ∧
    (∀ (θ c : ℝ), ∑ i : Fin 6, literalTailWeight θ (fun _ => c) i = 49 / 20) ∧
    (∀ {N : ℕ} (θ NA : ℝ) (g : Fin N → ℝ) (i : Fin N),
      avogadroRescaledWeight θ NA g i = boltzmannWeight θ (fun j => NA * g j) i) ∧
    (∀ {N : ℕ} (_hN : 0 < N) {θ NA : ℝ} (_hθ : 0 < θ) (_hNA : 0 < NA) (g : Fin N → ℝ) (i₀ k : Fin N),
      avogadroRescaledWeight θ NA g k / avogadroRescaledWeight θ NA g i₀ =
        (boltzmannWeight θ g k / boltzmannWeight θ g i₀) *
          Real.exp (-(NA - 1) * (g k - g i₀) / θ)) ∧
    (∀ {N : ℕ} (_hN : 0 < N) {θ NA δ : ℝ} (_hθ : 0 < θ) (_hNA : 0 < NA) (g : Fin N → ℝ) (i₀ k : Fin N),
      g i₀ + δ ≤ g k →
      avogadroRescaledWeight θ NA g k ≤ Real.exp (-NA * δ / θ)) ∧
    (∀ {N : ℕ} (_hN : 0 < N) {θ δ : ℝ} (_hθ : 0 < θ) (_hδ : 0 < δ) (g : Fin N → ℝ) (i₀ k : Fin N),
      g i₀ + δ ≤ g k →
      Tendsto (fun NA => avogadroRescaledWeight θ NA g k) atTop (nhds 0)) := by
  have hharmonic : ∀ {N : ℕ} (_hN : 0 < N) (θ c : ℝ),
      ∑ i : Fin N, literalTailWeight θ (fun _ => c) i =
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
    intro N _ θ c
    have hterm : ∀ i : Fin N,
        literalTailWeight θ (fun _ => c) i = 1 / ((N - i.val : ℕ) : ℝ) := by
      intro i
      unfold literalTailWeight
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin N => i ≤ j)).card = N - i.val := by
        have hbij :
            Finset.univ.filter (fun j : Fin N => i ≤ j) =
              (Finset.Ico i.val N).attach.image
                (fun x => (⟨x.val, (Finset.mem_Ico.mp x.property).2⟩ : Fin N)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          constructor
          · intro hij
            exact ⟨j.val, ⟨hij, j.isLt⟩, rfl⟩
          · rintro ⟨m, ⟨him, hmN⟩, hmj⟩
            have hval : m = j.val := congrArg Fin.val hmj
            change i.val ≤ j.val
            omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Ico]
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      rw [hcard]
      have hpos : (0 : ℝ) < ((N - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)
      field_simp [hpos.ne', (Real.exp_pos (-c / θ)).ne']
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun m => (1 : ℝ) / ((N - m : ℕ) : ℝ)) N]
    rw [← Finset.sum_range_reflect (fun k => (1 : ℝ) / ((k : ℝ) + 1)) N]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hnat : N - 1 - m + 1 = N - m := by omega
    have hcast : ((N - 1 - m : ℕ) : ℝ) + 1 = ((N - m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
  have hbound : ∀ {N : ℕ} (hN : 0 < N) {θ NA δ : ℝ} (_hθ : 0 < θ) (_hNA : 0 < NA)
      (g : Fin N → ℝ) (i₀ k : Fin N),
      g i₀ + δ ≤ g k → avogadroRescaledWeight θ NA g k ≤ Real.exp (-NA * δ / θ) := by
    intro N hN θ NA δ hθ hNA g i₀ k hgap
    unfold avogadroRescaledWeight boltzmannWeight boltzmannPartition
    have hle_Z : Real.exp (-g i₀ / (θ / NA)) ≤ ∑ j : Fin N, Real.exp (-g j / (θ / NA)) :=
      Finset.single_le_sum (f := fun j : Fin N => Real.exp (-g j / (θ / NA)))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have h1 : Real.exp (-g k / (θ / NA)) / (∑ j : Fin N, Real.exp (-g j / (θ / NA))) ≤
        Real.exp (-g k / (θ / NA)) / Real.exp (-g i₀ / (θ / NA)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hle_Z
    refine le_trans h1 ?_
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hsimp : -g k / (θ / NA) - -g i₀ / (θ / NA) = -NA * (g k - g i₀) / θ := by
      field_simp [hθ.ne', hNA.ne']
      ring
    rw [hsimp]
    exact div_le_div_of_nonneg_right (by nlinarith) hθ.le
  refine ⟨?_, hharmonic, ?_, ?_, ?_, ?_, hbound, ?_⟩
  · -- Final weight = 1 identically
    intro N hN θ g
    unfold literalTailWeight
    set last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hfilt : Finset.univ.filter (fun j : Fin N => last ≤ j) = {last} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hle
        have hlt := j.isLt
        have hval : N - 1 ≤ j.val := hle
        exact Fin.ext (by change j.val = N - 1; omega)
      · rintro rfl; exact le_rfl
    rw [hfilt, Finset.sum_singleton, div_self (Real.exp_pos _).ne']
  · -- H_N >= 3/2 for N >= 2
    intro N h2 θ c
    rw [hharmonic (by omega) θ c]
    have hsub : Finset.range 2 ⊆ Finset.range N := Finset.range_mono h2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
      hsub (fun k _ _ => by positivity)
    have h2val : ∑ k ∈ Finset.range 2, (1 : ℝ) / ((k : ℝ) + 1) = 3 / 2 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  · -- H_6 = 49/20
    intro θ c
    rw [hharmonic (by decide) θ c]
    simp [Finset.sum_range_succ]
    norm_num
  · -- Avogadro rescaling identity
    intro N θ NA g i
    unfold avogadroRescaledWeight boltzmannWeight boltzmannPartition
    have harg : ∀ j : Fin N, -g j / (θ / NA) = -(NA * g j) / θ := fun j => by
      rw [div_div_eq_mul_div]; ring
    simp_rw [harg]
  · -- Exact pairwise suppression ratio
    intro N hN θ NA hθ hNA g i₀ k
    unfold avogadroRescaledWeight boltzmannWeight
    rw [div_div_div_cancel_right₀ (boltzmannPartition_pos hN (θ / NA) g).ne',
      div_div_div_cancel_right₀ (boltzmannPartition_pos hN θ g).ne',
      ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    field_simp [hθ.ne', hNA.ne']
    ring
  · -- Exponential collapse to 0 as NA -> +infty
    intro N hN θ δ hθ hδ g i₀ k hgap
    refine squeeze_zero' (g := fun NA : ℝ => Real.exp (-NA * δ / θ)) ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with NA _
      exact (boltzmannWeight_pos hN (θ / NA) g k).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with NA hNA
      exact hbound hN hθ hNA g i₀ k hgap
    · have hlin : Tendsto (fun NA : ℝ => -(δ / θ) * NA) atTop atBot := by
        have hpos : 0 < δ / θ := div_pos hδ hθ
        have h := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
        refine h.congr (fun x => ?_)
        dsimp only [Function.comp_apply, id_eq]
        ring
      have hexp : Tendsto (fun NA : ℝ => Real.exp (-(δ / θ) * NA)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      refine hexp.congr (fun NA => ?_)
      congr 1
      ring

/-! ### Suite 7: Verbatim Published Errata 3 & 4 (Ligand 8 Table 1, Combinatorics & PA Variance) -/

/-- **Theorem 7 (Published Errata 3 & 4 — Table 1 Ligand 8 Inconsistency, Combinatorics & PA Variance)**:
    (1) **Published Erratum 3 (Table 1 Ligand 8 `IC_50 = 0.28 uM`, `DeltaG_exp = -42.56 kJ/mol`)**:
        At `T = 310 K`, Eq. (4) matches Ligands 6 (`-48.22`) and 5 (`-27.31`) within `< 0.005 kJ/mol`,
        yet evaluates Ligand 8 (`0.28 uM`) to `> -42.464 kJ/mol` (error `> 0.096 kJ/mol`, exceeding
        rounding tolerance by `> 19x`). Moreover, NO single positive thermal scale `RT > 0`
        whatsoever can simultaneously satisfy Table 1 for both Ligand 6 and Ligand 8 within `0.005`.
    (2) **Published Erratum 4a (Section 3.2 `24,310` Combinations vs. Permutations)**:
        `Nat.choose 17 9 = Nat.choose 17 8 = 24310`, whereas ordered 9-permutations equal
        `Nat.descFactorial 17 9 = 8821612800 = 9! * 24310` (`362,880x` larger).
    (3) **Published Erratum 4b (Section 3.2 Principal-Axis Twice-the-Variance Dimensional Failure)**:
        The standard-deviation outlier criterion `|x| > 2 sigma` is strictly invariant under all
        positive energy-unit rescalings `s > 0`, whereas the literal variance criterion
        `|x| > 2 sigma^2` fails unit invariance for EVERY `x != 0`, `sigma > 0` (there exist unit
        scales `s1, s2 > 0` flipping its truth value). -/
theorem solution_errata_table1_ligand8_and_combinatorics :
    (|chengPrusoffDeltaG paperGasConst paperTempExp witnessLig6IC50 paperSubConc paperKm -
        (-4822 / 100)| < 1 / 200) ∧
    (|chengPrusoffDeltaG paperGasConst paperTempExp witnessLig5IC50 paperSubConc paperKm -
        (-2731 / 100)| < 1 / 200) ∧
    (chengPrusoffDeltaG paperGasConst paperTempExp witnessLig8IC50 paperSubConc paperKm -
        (-4256 / 100) > 96 / 1000) ∧
    (∀ RT : ℝ, 0 < RT →
      ¬(|RT * Real.log (chengPrusoffKi witnessLig6IC50 paperSubConc paperKm) - (-4822 / 100)| ≤ 1 / 200 ∧
        |RT * Real.log (chengPrusoffKi witnessLig8IC50 paperSubConc paperKm) - (-4256 / 100)| ≤ 1 / 200)) ∧
    (Nat.choose 17 9 = 24310 ∧ Nat.choose 17 8 = 24310 ∧
      Nat.descFactorial 17 9 = 8821612800 ∧
      Nat.descFactorial 17 9 = Nat.factorial 9 * Nat.choose 17 9 ∧
      Nat.factorial 9 = 362880) ∧
    (∀ {s x σ : ℝ}, 0 < s → (paStdDevCriterion (s * x) (s * σ) ↔ paStdDevCriterion x σ)) ∧
    (∀ {x σ : ℝ}, x ≠ 0 → 0 < σ →
      (∃ s₁ > 0, paVarianceCriterion (s₁ * x) (s₁ ^ 2 * σ ^ 2)) ∧
      (∃ s₂ > 0, ¬paVarianceCriterion (s₂ * x) (s₂ ^ 2 * σ ^ 2))) := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hlogK6 : Real.log (chengPrusoffKi witnessLig6IC50 paperSubConc paperKm) =
      Real.log 3 - (10 * Real.log 2 + 8 * Real.log 5) := by
    have hki : chengPrusoffKi witnessLig6IC50 paperSubConc paperKm = 3 / (2 ^ 10 * 5 ^ 8 : ℝ) := by
      unfold chengPrusoffKi witnessLig6IC50 paperSubConc paperKm; norm_num
    rw [hki, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hlogK5 : Real.log (chengPrusoffKi witnessLig5IC50 paperSubConc paperKm) =
      -(6 * Real.log 2 + 4 * Real.log 5) := by
    have hki : chengPrusoffKi witnessLig5IC50 paperSubConc paperKm = (2 ^ 6 * 5 ^ 4 : ℝ)⁻¹ := by
      unfold chengPrusoffKi witnessLig5IC50 paperSubConc paperKm; norm_num
    rw [hki, Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hlogK8 : Real.log (chengPrusoffKi witnessLig8IC50 paperSubConc paperKm) =
      Real.log 7 - (8 * Real.log 2 + 8 * Real.log 5) := by
    have hki : chengPrusoffKi witnessLig8IC50 paperSubConc paperKm = 7 / (2 ^ 8 * 5 ^ 8 : ℝ) := by
      unfold chengPrusoffKi witnessLig8IC50 paperSubConc paperKm; norm_num
    rw [hki, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hK6_lo : (-1870844 : ℝ) / 100000 < Real.log (chengPrusoffKi witnessLig6IC50 paperSubConc paperKm) := by
    rw [hlogK6]; linarith
  have hK6_hi : Real.log (chengPrusoffKi witnessLig6IC50 paperSubConc paperKm) < (-1870835 : ℝ) / 100000 := by
    rw [hlogK6]; linarith
  have hK5_lo : (-1059665 : ℝ) / 100000 < Real.log (chengPrusoffKi witnessLig5IC50 paperSubConc paperKm) := by
    rw [hlogK5]; linarith
  have hK5_hi : Real.log (chengPrusoffKi witnessLig5IC50 paperSubConc paperKm) < (-1059662 : ℝ) / 100000 := by
    rw [hlogK5]; linarith
  have hK8_lo : (-1647479 : ℝ) / 100000 < Real.log (chengPrusoffKi witnessLig8IC50 paperSubConc paperKm) := by
    rw [hlogK8]; linarith
  have hK8_hi : Real.log (chengPrusoffKi witnessLig8IC50 paperSubConc paperKm) < (-1647476 : ℝ) / 100000 := by
    rw [hlogK8]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Ligand 6 at 310 K within 0.005 of -48.22
    unfold chengPrusoffDeltaG paperGasConst paperTempExp
    rw [abs_lt]
    constructor <;> nlinarith
  · -- Ligand 5 at 310 K within 0.005 of -27.31
    unfold chengPrusoffDeltaG paperGasConst paperTempExp
    rw [abs_lt]
    constructor <;> nlinarith
  · -- Ligand 8 at 310 K differs from -42.56 by > 0.096 kJ/mol
    unfold chengPrusoffDeltaG paperGasConst paperTempExp
    nlinarith
  · -- Model-free (R, T)-independent impossibility between Ligand 6 and Ligand 8
    intro RT hRT hboth
    rcases hboth with ⟨h6, h8⟩
    rw [abs_le] at h6 h8
    -- From Ligand 6: -48.225 <= RT * ln K6 < RT * (-18.70841) => RT < 48.225 / 18.70841 < 2.5778
    have hRT_hi : RT < 25778 / 10000 := by nlinarith
    -- From Ligand 8: RT * (-16.47479) < RT * ln K8 <= -42.555 => RT > 42.555 / 16.47479 > 2.5830
    have hRT_lo : (25830 : ℝ) / 10000 < RT := by nlinarith
    linarith
  · -- Exact combinatorics: C(17, 9) = 24310 vs P(17, 9) = 8821612800
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · -- Unit scale invariance of |x| > 2 sigma
    intro s x σ hs
    unfold paStdDevCriterion
    rw [abs_mul, abs_of_pos hs]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · -- Unit scale non-invariance of |x| > 2 sigma^2
    intro x σ hx hσ
    have habs_pos : 0 < |x| := abs_pos.mpr hx
    have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
    constructor
    · refine ⟨|x| / (4 * σ ^ 2), by positivity, ?_⟩
      unfold paVarianceCriterion
      have hs_pos : 0 < |x| / (4 * σ ^ 2) := by positivity
      rw [abs_mul, abs_of_pos hs_pos]
      have hcalc : |x| / (4 * σ ^ 2) * |x| - 2 * ((|x| / (4 * σ ^ 2)) ^ 2 * σ ^ 2) =
          |x| ^ 2 / (8 * σ ^ 2) := by
        field_simp [hσ.ne']
        ring
      have hpos : 0 < |x| ^ 2 / (8 * σ ^ 2) := by positivity
      linarith
    · refine ⟨|x| / σ ^ 2, by positivity, ?_⟩
      unfold paVarianceCriterion
      have hs_pos : 0 < |x| / σ ^ 2 := by positivity
      rw [abs_mul, abs_of_pos hs_pos]
      have hcalc : |x| / σ ^ 2 * |x| - 2 * ((|x| / σ ^ 2) ^ 2 * σ ^ 2) = -(|x| ^ 2 / σ ^ 2) := by
        field_simp [hσ.ne']
        ring
      have hneg : -(|x| ^ 2 / σ ^ 2) < 0 := by
        have : 0 < |x| ^ 2 / σ ^ 2 := by positivity
        linarith
      linarith

end

end BioProblems.IterativeBoltzmannLIEBinding
