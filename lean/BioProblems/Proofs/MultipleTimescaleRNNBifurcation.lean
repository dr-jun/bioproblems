import BioProblems.Statements.MultipleTimescaleRNNBifurcation

/-!
# Verified Proofs: Multiple-Timescale Recurrent Neural Networks

Machine-verified Lean 4.33.1 + Mathlib proofs of all five target theorems in
`BioProblems.Statements.MultipleTimescaleRNNBifurcation` for Kurikawa & Kaneko (2021),
*Frontiers in Computational Neuroscience* 15:743537 (DOI `10.3389/fncom.2021.743537`).
-/

namespace BioProblems.Proofs.MultipleTimescaleRNNBifurcation

open BioProblems.Statements.MultipleTimescaleRNNBifurcation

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

private lemma tanh_eq_iff_exp (z m : ℝ) (hm2 : m < 1) :
    Real.tanh z = m ↔ Real.exp (2 * z) = (1 + m) / (1 - m) := by
  have htanh : Real.tanh z = (Real.exp (2 * z) - 1) / (Real.exp (2 * z) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
    have hsum_pos : 0 < Real.exp z + Real.exp (-z) := by positivity
    have hsum_ne : Real.exp z + Real.exp (-z) ≠ 0 := ne_of_gt hsum_pos
    have h2 : Real.exp (2 * z) = Real.exp z * Real.exp z := by
      rw [two_mul, Real.exp_add]
    have hinv : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    have hden2 : Real.exp (2 * z) + 1 ≠ 0 := by positivity
    rw [h2, hinv]
    field_simp [hexp, hsum_ne, hden2]
  rw [htanh]
  have hden1 : Real.exp (2 * z) + 1 ≠ 0 := by positivity
  have h1m : 1 - m ≠ 0 := by linarith
  constructor
  · intro h
    have h' : Real.exp (2 * z) - 1 = m * (Real.exp (2 * z) + 1) := (div_eq_iff hden1).mp h
    rw [eq_div_iff h1m]
    linarith
  · intro h
    have h' : Real.exp (2 * z) * (1 - m) = 1 + m := (eq_div_iff h1m).mp h
    rw [div_eq_iff hden1]
    linarith

private lemma invBias_neg (βx J m : ℝ) (hm1 : -1 < m) (hm2 : m < 1) :
    invBias βx J (-m) = -invBias βx J m := by
  unfold invBias
  have h1 : (1 + -m) / (1 - -m) = ((1 + m) / (1 - m))⁻¹ := by
    have ha : 1 + m ≠ 0 := by linarith
    have hb : 1 - m ≠ 0 := by linarith
    field_simp [ha, hb]
    ring
  rw [h1, Real.log_inv]
  ring

private lemma hasDerivAt_invBias (βx J m : ℝ) (hβ : 0 < βx) (hm1 : -1 < m) (hm2 : m < 1) :
    HasDerivAt (invBias βx J) (1 / (βx * (1 - m ^ 2)) - J) m := by
  unfold invBias
  have hp : 0 < 1 + m := by linarith
  have hq : 0 < 1 - m := by linarith
  have hratio_ne : (1 + m) / (1 - m) ≠ 0 := ne_of_gt (div_pos hp hq)
  have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 m := (hasDerivAt_id m).const_add (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) m := (hasDerivAt_id m).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - m) - (1 + m) * (-1)) / (1 - m) ^ 2) m :=
    hnum.div hden (ne_of_gt hq)
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
      (((1 * (1 - m) - (1 + m) * (-1)) / (1 - m) ^ 2) / ((1 + m) / (1 - m))) m :=
    hdiv.log hratio_ne
  have hlin : HasDerivAt (fun x : ℝ => J * x) (J * 1) m := (hasDerivAt_id m).const_mul J
  have hall := (hlog.const_mul (1 / (2 * βx))).sub hlin
  refine hall.congr_deriv ?_
  have hβne : βx ≠ 0 := ne_of_gt hβ
  have h1m2 : 1 - m ^ 2 ≠ 0 := by nlinarith
  have hpne : 1 + m ≠ 0 := ne_of_gt hp
  have hqne : 1 - m ≠ 0 := ne_of_gt hq
  field_simp [hβne, hpne, hqne, h1m2]
  ring

private lemma continuousOn_invBias (βx J : ℝ) (hβ : 0 < βx) :
    ContinuousOn (invBias βx J) (Set.Ioo (-1 : ℝ) 1) := by
  intro m hm
  exact (hasDerivAt_invBias βx J m hβ hm.1 hm.2).continuousAt.continuousWithinAt

private lemma invBias_iff_fp (βx J m h : ℝ) (hβ : 0 < βx) (hm1 : -1 < m) (hm2 : m < 1) :
    Real.tanh (βx * (J * m + h)) = m ↔ h = invBias βx J m := by
  rw [tanh_eq_iff_exp _ _ hm2]
  have hpos : 0 < (1 + m) / (1 - m) := div_pos (by linarith) (by linarith)
  have hβne : βx ≠ 0 := ne_of_gt hβ
  constructor
  · intro hexp
    have hlog : 2 * (βx * (J * m + h)) = Real.log ((1 + m) / (1 - m)) := by
      rw [← hexp, Real.log_exp]
    unfold invBias
    field_simp [hβne]
    linarith
  · intro hh
    rw [hh]
    unfold invBias
    have harg : 2 * (βx * (J * m + ((1 / (2 * βx)) * Real.log ((1 + m) / (1 - m)) - J * m))) =
        Real.log ((1 + m) / (1 - m)) := by
      field_simp [hβne]
      ring
    rw [harg, Real.exp_log hpos]

private lemma rowNormDeriv_formula {N : ℕ} (τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ)
    (x ξ : Fin N → ℝ) (i : Fin N) (hN : 0 < N) (hτ : 0 < τsyn) :
    rowNormDeriv τsyn JX x ξ i =
      (2 / ((N : ℝ) * τsyn)) * (ξ i - x i) * localField JX x i * (1 - rowSqNorm JX i) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hτ_ne : τsyn ≠ 0 := ne_of_gt hτ
  have hden_ne : (N : ℝ) * τsyn ≠ 0 := mul_ne_zero hN_ne hτ_ne
  set u := localField JX x i
  have hstep : rowNormDeriv τsyn JX x ξ i =
      (2 * (ξ i - x i) / ((N : ℝ) * τsyn)) *
        ((∑ j ∈ Finset.univ.erase i, JX i j * x j) -
          u * (∑ j ∈ Finset.univ.erase i, (JX i j) ^ 2)) := by
    unfold rowNormDeriv learningVelocity
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [hji, ↓reduceIte]
    change 2 * JX i j * ((ξ i - x i) * (x j - u * JX i j) / ((N : ℝ) * τsyn)) = _
    field_simp [hden_ne]
  rw [hstep]
  change (2 * (ξ i - x i) / ((N : ℝ) * τsyn)) * (u - u * rowSqNorm JX i) =
      2 / ((N : ℝ) * τsyn) * (ξ i - x i) * u * (1 - rowSqNorm JX i)
  field_simp [hden_ne]

/-- Theorem 1: Hypercube inward flow, apical-dendrite ceiling, exact partial-derivative Jacobian,
    constant 2N-D divergence, and saturation diagonal-dominance stability (Eqs. 1-3). -/
theorem solution_fast_slow_hypercube_and_jacobian_stability :
    TargetFastSlowHypercubeAndJacobianStability := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Apical ceiling and strict hypercube inward flow
    intro N τx τy βx βy JX JXY x y η i hτx hτy
    refine ⟨Real.abs_tanh_lt_one _, ?_, ?_, ?_, ?_⟩
    · intro hx
      unfold fastRhs
      rw [hx]
      have hlt : Real.tanh (βx * totalInput JX JXY x y η i) < 1 := (abs_lt.mp (Real.abs_tanh_lt_one _)).2
      exact div_neg_of_neg_of_pos (by linarith) hτx
    · intro hx
      unfold fastRhs
      rw [hx]
      have hgt : -1 < Real.tanh (βx * totalInput JX JXY x y η i) := (abs_lt.mp (Real.abs_tanh_lt_one _)).1
      exact div_pos (by linarith) hτx
    · intro hy
      unfold slowRhs
      rw [hy]
      have hlt : Real.tanh (βy * x i) < 1 := (abs_lt.mp (Real.abs_tanh_lt_one _)).2
      exact div_neg_of_neg_of_pos (by linarith) hτy
    · intro hy
      unfold slowRhs
      rw [hy]
      have hgt : -1 < Real.tanh (βy * x i) := (abs_lt.mp (Real.abs_tanh_lt_one _)).1
      exact div_pos (by linarith) hτy
  · -- Part 2: Exact partial-derivative Jacobian
    intro N τx βx JX JXY x y η i j _hτx
    by_cases hij : i = j
    · subst hij
      have hlocal_const : ∀ s : ℝ,
          localField JX (Function.update x i s) i = localField JX x i := by
        intro s
        unfold localField
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [Function.update, hki]
      have hfun : (fun s => fastRhs τx βx JX JXY (Function.update x i s) y η i) =
          (fun s => (Real.tanh (βx * totalInput JX JXY x y η i) - s) / τx) := by
        ext s
        unfold fastRhs totalInput
        rw [hlocal_const s, Function.update_self]
      rw [hfun]
      have hsub : HasDerivAt (fun s => Real.tanh (βx * totalInput JX JXY x y η i) - s) (-1) (x i) :=
        (hasDerivAt_id (x i)).const_sub _
      have hdiv := hsub.div_const τx
      refine hdiv.congr_deriv ?_
      unfold fastJacobian
      simp only [Matrix.of_apply, ↓reduceIte]
    · have hji : j ≠ i := Ne.symm hij
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hlocal_lin : ∀ s : ℝ,
          localField JX (Function.update x j s) i =
            JX i j * s + ∑ k ∈ (Finset.univ.erase i).erase j, JX i k * x k := by
        intro s
        unfold localField
        rw [← Finset.add_sum_erase _ _ hj_mem]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [Function.update, hkj]
      have hlocal_at : localField JX x i =
          JX i j * x j + ∑ k ∈ (Finset.univ.erase i).erase j, JX i k * x k := by
        simpa [Function.update_eq_self] using hlocal_lin (x j)
      have hfun : (fun s => fastRhs τx βx JX JXY (Function.update x j s) y η i) =
          (fun s =>
            (Real.tanh (βx * ((JX i j * s + ∑ k ∈ (Finset.univ.erase i).erase j, JX i k * x k) +
              Real.tanh (apicalInput JXY y i) + η i)) - x i) / τx) := by
        ext s
        unfold fastRhs totalInput
        rw [hlocal_lin s, Function.update_of_ne hij]
      rw [hfun]
      have hinner : HasDerivAt
          (fun s => βx * ((JX i j * s + ∑ k ∈ (Finset.univ.erase i).erase j, JX i k * x k) +
            Real.tanh (apicalInput JXY y i) + η i))
          (βx * (JX i j * 1)) (x j) := by
        have h1 : HasDerivAt (fun s => JX i j * s) (JX i j * 1) (x j) :=
          (hasDerivAt_id (x j)).const_mul (JX i j)
        have h2 := h1.add_const (∑ k ∈ (Finset.univ.erase i).erase j, JX i k * x k)
        have h3 := h2.add_const (Real.tanh (apicalInput JXY y i))
        have h4 := h3.add_const (η i)
        exact h4.const_mul βx
      have htanh : HasDerivAt
          (fun s => Real.tanh (βx * ((JX i j * s + ∑ k ∈ (Finset.univ.erase i).erase j, JX i k * x k) +
            Real.tanh (apicalInput JXY y i) + η i)))
          ((1 - Real.tanh (βx * ((JX i j * x j + ∑ k ∈ (Finset.univ.erase i).erase j, JX i k * x k) +
            Real.tanh (apicalInput JXY y i) + η i)) ^ 2) * (βx * (JX i j * 1))) (x j) :=
        (hasDerivAt_tanh_eq _).comp (x j) hinner
      have hfull := (htanh.sub_const (x i)).div_const τx
      refine hfull.congr_deriv ?_
      unfold fastJacobian totalInput
      simp only [Matrix.of_apply, hij, ↓reduceIte]
      rw [← hlocal_at]
      ring
  · -- Part 3: Exact constant trace and 2N-D phase-space contraction
    intro N τx τy βx JX JXY x y η hN hτx hτy
    have htr : (fastJacobian τx βx JX JXY x y η).trace = -(N : ℝ) / τx := by
      unfold Matrix.trace Matrix.diag fastJacobian
      simp only [Matrix.of_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    refine ⟨htr, ?_, ?_⟩
    · rw [htr]
      ring
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hinv : 0 < 1 / τx + 1 / τy := add_pos (one_div_pos.mpr hτx) (one_div_pos.mpr hτy)
      nlinarith
  · -- Part 4: Saturation diagonal-dominance stability (all real eigenvalues < 0)
    intro N τx βx JX JXY x y η v lam hτx hβx hfp hdom hv heig
    have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hv
      ext i
      exact absurd (Finset.mem_univ i) (by rw [hempty]; exact Finset.notMem_empty i)
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hnonempty
    have hvi0_pos : 0 < |v i0| := by
      by_contra hle
      push Not at hle
      apply hv
      ext i
      have hi : |v i| ≤ 0 := le_trans (hi0_max i (Finset.mem_univ i)) hle
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    have hfp_i0 : Real.tanh (βx * totalInput JX JXY x y η i0) = x i0 := by
      have h0 := hfp i0
      unfold fastRhs at h0
      have hnum : Real.tanh (βx * totalInput JX JXY x y η i0) - x i0 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hτx)
      linarith
    have hx_lt_one : |x i0| < 1 := by
      rw [← hfp_i0]
      exact Real.abs_tanh_lt_one _
    have h1mx_nonneg : 0 ≤ 1 - (x i0) ^ 2 := by
      have hsq : (x i0) ^ 2 < 1 := by
        have := abs_lt.mp hx_lt_one
        nlinarith
      linarith
    have heig_i0 : (fastJacobian τx βx JX JXY x y η).mulVec v i0 = lam * v i0 := by
      simpa using congrArg (fun f => f i0) heig
    have hmul_expand : (fastJacobian τx βx JX JXY x y η).mulVec v i0 =
        (-1 / τx) * v i0 +
          ∑ j ∈ Finset.univ.erase i0,
            ((βx / τx) * (1 - (x i0) ^ 2) * JX i0 j) * v j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      unfold fastJacobian
      simp only [Matrix.of_apply, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hne : i0 ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp only [hne, ↓reduceIte, hfp_i0]
    have htmp : lam * v i0 = (-1 / τx) * v i0 +
        ∑ j ∈ Finset.univ.erase i0, ((βx / τx) * (1 - (x i0) ^ 2) * JX i0 j) * v j :=
      heig_i0.symm.trans hmul_expand
    have hshift : (lam + 1 / τx) * v i0 =
        ∑ j ∈ Finset.univ.erase i0,
          ((βx / τx) * (1 - (x i0) ^ 2) * JX i0 j) * v j := by
      calc
        (lam + 1 / τx) * v i0 = lam * v i0 + (1 / τx) * v i0 := by ring
        _ = (-1 / τx) * v i0 +
              (∑ j ∈ Finset.univ.erase i0, ((βx / τx) * (1 - (x i0) ^ 2) * JX i0 j) * v j) +
              (1 / τx) * v i0 := by rw [htmp]
        _ = ∑ j ∈ Finset.univ.erase i0, ((βx / τx) * (1 - (x i0) ^ 2) * JX i0 j) * v j := by ring
    by_contra hlam_nonneg
    push Not at hlam_nonneg
    have hlam_add_pos : 0 < lam + 1 / τx := by
      have := one_div_pos.mpr hτx
      linarith
    have hcoeff_nonneg : 0 ≤ (βx / τx) * (1 - (x i0) ^ 2) :=
      mul_nonneg (div_nonneg (le_of_lt hβx) (le_of_lt hτx)) h1mx_nonneg
    have hbound1 : (1 / τx) * |v i0| ≤ |(lam + 1 / τx) * v i0| := by
      rw [abs_mul, abs_of_pos hlam_add_pos]
      nlinarith
    have hbound2 : |(lam + 1 / τx) * v i0| ≤
        (βx / τx) * (1 - (x i0) ^ 2) * (∑ j ∈ Finset.univ.erase i0, |JX i0 j|) * |v i0| := by
      rw [hshift]
      calc
        |∑ j ∈ Finset.univ.erase i0, ((βx / τx) * (1 - (x i0) ^ 2) * JX i0 j) * v j|
            ≤ ∑ j ∈ Finset.univ.erase i0, |((βx / τx) * (1 - (x i0) ^ 2) * JX i0 j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i0, ((βx / τx) * (1 - (x i0) ^ 2) * |JX i0 j|) * |v i0| := by
          refine Finset.sum_le_sum ?_
          intro j _
          rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nonneg]
          have hvj : |v j| ≤ |v i0| := hi0_max j (Finset.mem_univ j)
          exact mul_le_mul_of_nonneg_left hvj (mul_nonneg hcoeff_nonneg (abs_nonneg _))
        _ = (βx / τx) * (1 - (x i0) ^ 2) * (∑ j ∈ Finset.univ.erase i0, |JX i0 j|) * |v i0| := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hstrict :
        (βx / τx) * (1 - (x i0) ^ 2) * (∑ j ∈ Finset.univ.erase i0, |JX i0 j|) * |v i0| <
          (1 / τx) * |v i0| := by
      have hdom_i0 := hdom i0
      have hdiv_lt : (βx / τx) * (1 - (x i0) ^ 2) * (∑ j ∈ Finset.univ.erase i0, |JX i0 j|) < 1 / τx := by
        have hrew : (βx / τx) * (1 - (x i0) ^ 2) * (∑ j ∈ Finset.univ.erase i0, |JX i0 j|) =
            (βx * (1 - (x i0) ^ 2) * (∑ j ∈ Finset.univ.erase i0, |JX i0 j|)) / τx := by ring
        rw [hrew]
        exact (div_lt_div_iff_of_pos_right hτx).mpr hdom_i0
      exact mul_lt_mul_of_pos_right hdiv_lt hvi0_pos
    linarith

/-- Theorem 2: Exact slow-variable exponential history kernel, non-Markov shared-state separation,
    and exact optimality of Section 2.3's `θ = 0.5` stopping threshold and general `k`-step depth. -/
theorem solution_slow_history_kernel_and_half_threshold_optimality :
    TargetSlowHistoryKernelAndHalfThresholdOptimality := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact ODE integration of Eq. (2) on a constant binary pattern
    intro τy βy ξ y hτy hξ hy t
    have hτy_ne : τy ≠ 0 := ne_of_gt hτy
    have htanh_ξ : Real.tanh (βy * ξ) = ξ * Real.tanh βy := by
      rcases hξ with rfl | rfl <;> simp
    let g : ℝ → ℝ := fun s => Real.exp (s / τy) * (y s - ξ * Real.tanh βy)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / τy)) (Real.exp (s / τy) * (1 / τy)) s :=
        ((hasDerivAt_id s).div_const τy).exp
      have hsub : HasDerivAt (fun u : ℝ => y u - ξ * Real.tanh βy) ((Real.tanh (βy * ξ) - y s) / τy) s :=
        (hy s).sub_const _
      have hprod := hexp.mul hsub
      refine hprod.congr_deriv ?_
      rw [htanh_ξ]
      field_simp [hτy_ne]
      ring
    have hg_const : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
        (fun s => (hg_deriv s).deriv) t 0
    dsimp only [g] at hg_const
    simp only [zero_div, Real.exp_zero, one_mul] at hg_const
    have hneg : Real.exp (-t / τy) * Real.exp (t / τy) = 1 := by
      rw [← Real.exp_add]
      have h0 : -t / τy + t / τy = 0 := by ring
      rw [h0, Real.exp_zero]
    have hmul := congrArg (fun z => Real.exp (-t / τy) * z) hg_const
    have hleft : Real.exp (-t / τy) * (Real.exp (t / τy) * (y t - ξ * Real.tanh βy)) =
        y t - ξ * Real.tanh βy := by
      rw [← mul_assoc, hneg, one_mul]
    rw [hleft] at hmul
    linarith
  · -- Part 2: Non-Markov shared-state separation law
    intro τy βy x y1 y2 hτy hy1 hy2
    have hτy_ne : τy ≠ 0 := ne_of_gt hτy
    let g : ℝ → ℝ := fun s => Real.exp (s / τy) * (y1 s - y2 s)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / τy)) (Real.exp (s / τy) * (1 / τy)) s :=
        ((hasDerivAt_id s).div_const τy).exp
      have hdiff : HasDerivAt (fun u : ℝ => y1 u - y2 u)
          ((Real.tanh (βy * x s) - y1 s) / τy - (Real.tanh (βy * x s) - y2 s) / τy) s :=
        (hy1 s).sub (hy2 s)
      have hprod := hexp.mul hdiff
      refine hprod.congr_deriv ?_
      field_simp [hτy_ne]
      ring
    have hsep : ∀ t : ℝ, y1 t - y2 t = Real.exp (-t / τy) * (y1 0 - y2 0) := by
      intro t
      have hg_const : g t = g 0 :=
        is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
          (fun s => (hg_deriv s).deriv) t 0
      dsimp only [g] at hg_const
      simp only [zero_div, Real.exp_zero, one_mul] at hg_const
      have hneg : Real.exp (-t / τy) * Real.exp (t / τy) = 1 := by
        rw [← Real.exp_add]
        have h0 : -t / τy + t / τy = 0 := by ring
        rw [h0, Real.exp_zero]
      have hmul := congrArg (fun z => Real.exp (-t / τy) * z) hg_const
      rw [← mul_assoc, hneg, one_mul] at hmul
      exact hmul
    refine ⟨hsep, ?_⟩
    intro hne t heq
    have h0 := hsep t
    rw [heq, sub_self] at h0
    have hprod_zero := h0.symm
    have hexp_ne : Real.exp (-t / τy) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hdiff0 : y1 0 - y2 0 = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hexp_ne
    exact hne (sub_eq_zero.mp hdiff0)
  · -- Part 3: Residence time Δ(θ) = τ_y ln(1/(1-θ)) and retention factor 1 - θ
    intro τy θ hτy hθ0 hθ1
    dsimp only
    have h1m_pos : 0 < 1 - θ := by linarith
    have hgt1 : 1 < 1 / (1 - θ) := (one_lt_div h1m_pos).mpr (by linarith)
    have hlog_pos : 0 < Real.log (1 / (1 - θ)) := Real.log_pos hgt1
    have hτy_ne : τy ≠ 0 := ne_of_gt hτy
    have hexp : Real.exp (-(τy * Real.log (1 / (1 - θ))) / τy) = 1 - θ := by
      have hdiv : -(τy * Real.log (1 / (1 - θ))) / τy = Real.log (1 - θ) := by
        rw [Real.log_div one_ne_zero (ne_of_gt h1m_pos), Real.log_one, zero_sub]
        field_simp [hτy_ne]
      rw [hdiv, Real.exp_log h1m_pos]
    refine ⟨mul_pos hτy hlog_pos, hexp, ?_⟩
    rw [hexp]
    ring
  · -- Part 4: Exact optimality of θ = 1/2 for H_1(θ) = θ(1 - θ)
    intro θ _
    unfold historyAmplitude
    simp only [pow_one]
    constructor
    · nlinarith [sq_nonneg (θ - 1 / 2)]
    · constructor
      · intro heq
        have hsq : (θ - 1 / 2) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hsq]
      · intro hθ
        rw [hθ]
        norm_num
  · -- Part 5: General k-step optimum θ_k^* = 1/(k+1) and fixed θ = 1/2 geometric decay
    intro k hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hopt_val : historyAmplitude k (1 / ((k : ℝ) + 1)) = (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1) := by
      unfold historyAmplitude
      have hsub : (1 : ℝ) - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [ne_of_gt hk1_pos]
        ring
      rw [hsub, div_pow, pow_succ]
      field_simp [ne_of_gt hk1_pos]
    refine ⟨hopt_val, ?_, ?_⟩
    · intro θ hθ
      rw [← hopt_val]
      have hderiv : ∀ x : ℝ, HasDerivAt (historyAmplitude k)
          ((1 - x) ^ (k - 1) * (1 - ((k : ℝ) + 1) * x)) x := by
        intro x
        unfold historyAmplitude
        have h1 : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
        have hpow : HasDerivAt (fun u : ℝ => (1 - u) ^ k) ((k : ℝ) * (1 - x) ^ (k - 1) * (-1)) x :=
          h2.pow k
        have hprod := h1.mul hpow
        refine hprod.congr_deriv ?_
        have hsplit : (1 - x) ^ k = (1 - x) ^ (k - 1) * (1 - x) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hsplit]
        ring
      have hcont : Continuous (historyAmplitude k) :=
        continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)
      have hθ_star_mem_lo : (1 / ((k : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1)) :=
        ⟨div_nonneg zero_le_one (le_of_lt hk1_pos), le_rfl⟩
      have hθ_star_mem_hi : (1 / ((k : ℝ) + 1)) ∈ Set.Icc (1 / ((k : ℝ) + 1)) 1 := by
        refine ⟨le_rfl, (div_le_one hk1_pos).mpr ?_⟩
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      by_cases hle : θ ≤ 1 / ((k : ℝ) + 1)
      · have hmono : MonotoneOn (historyAmplitude k) (Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1))) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
            (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x).deriv]
          have h1mx : 0 ≤ 1 - x := by
            have hx_le1 : x ≤ 1 := le_trans (le_of_lt hx.2) hθ_star_mem_hi.2
            linarith
          have hfac : 0 ≤ 1 - ((k : ℝ) + 1) * x := by
            have := (lt_div_iff₀ hk1_pos).mp hx.2
            linarith
          exact mul_nonneg (pow_nonneg h1mx _) hfac
        exact hmono ⟨hθ.1, hle⟩ hθ_star_mem_lo hle
      · push Not at hle
        have hanti : AntitoneOn (historyAmplitude k) (Set.Icc (1 / ((k : ℝ) + 1)) 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
            (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x).deriv]
          have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
          have hfac : 1 - ((k : ℝ) + 1) * x ≤ 0 := by
            have := (div_lt_iff₀ hk1_pos).mp hx.1
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1mx _) hfac
        exact hanti hθ_star_mem_hi ⟨le_of_lt hle, hθ.2⟩ (le_of_lt hle)
    · unfold historyAmplitude
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf, pow_succ, one_div_pow]
      ring

private lemma invBias_strictMono_subcritical (βx J : ℝ) (hβ : 0 < βx) (_hJ : 0 < J)
    (hsub : βx * J ≤ 1) :
    StrictMonoOn (invBias βx J) (Set.Ioo (-1 : ℝ) 1) := by
  have hnonneg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ deriv (invBias βx J) x := by
    intro x hx
    rw [(hasDerivAt_invBias βx J x hβ hx.1 hx.2).deriv]
    have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden : 0 < βx * (1 - x ^ 2) := mul_pos hβ h1mx
    have hprod : J * (βx * (1 - x ^ 2)) ≤ 1 := by
      have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      nlinarith
    have hge : J ≤ 1 / (βx * (1 - x ^ 2)) := (le_div_iff₀ hden).mpr hprod
    linarith
  have hm : MonotoneOn (invBias βx J) (Set.Ioo (-1 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo (-1 : ℝ) 1) (continuousOn_invBias βx J hβ)
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_invBias βx J x hβ hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact hnonneg x hx
  intro a ha b hb hab
  rcases lt_or_eq_of_le (hm ha hb (le_of_lt hab)) with hlt | heq
  · exact hlt
  · exfalso
    have hconst : ∀ x ∈ Set.Icc a b, invBias βx J x = invBias βx J a := by
      intro x hx
      have hx_oo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
      have h1 := hm ha hx_oo hx.1
      have h2 := hm hx_oo hb hx.2
      linarith
    have hex : ∃ c ∈ Set.Ioo a b, c ≠ 0 := by
      by_cases hmid : (a + b) / 2 = 0
      · exact ⟨(a + 3 * b) / 4, ⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hmid⟩
    obtain ⟨c, hc, hc0⟩ := hex
    have hc_oo : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_trans ha.1 hc.1, lt_trans hc.2 hb.2⟩
    have hderiv_pos : 0 < deriv (invBias βx J) c := by
      rw [(hasDerivAt_invBias βx J c hβ hc_oo.1 hc_oo.2).deriv]
      have h1mc : 0 < 1 - c ^ 2 := by nlinarith [hc_oo.1, hc_oo.2]
      have hden : 0 < βx * (1 - c ^ 2) := mul_pos hβ h1mc
      have hcsq : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
      have hprod : J * (βx * (1 - c ^ 2)) < 1 := by nlinarith
      have hgt : J < 1 / (βx * (1 - c ^ 2)) := (lt_div_iff₀ hden).mpr hprod
      linarith
    have hderiv_zero : deriv (invBias βx J) c = 0 := by
      have hev : invBias βx J =ᶠ[nhds c] fun _ => invBias βx J a := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
        exact hconst x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      rw [hev.deriv_eq, deriv_const]
    linarith

private lemma supercritical_coexistence_and_annihilation (βx J : ℝ) (hβ : 0 < βx) (hJ : 0 < J)
    (hsup : 1 < βx * J) :
    let mp := foldPoint βx J
    let hc := criticalBias βx J
    0 < mp ∧ mp < 1 ∧
    1 / (βx * (1 - mp ^ 2)) - J = 0 ∧
    0 < hc ∧
    (∀ h : ℝ, |h| < hc →
      ∃ m1 m2 m3 : ℝ,
        -1 < m1 ∧ m1 < -mp ∧ -mp < m2 ∧ m2 < mp ∧ mp < m3 ∧ m3 < 1 ∧
        Real.tanh (βx * (J * m1 + h)) = m1 ∧
        Real.tanh (βx * (J * m2 + h)) = m2 ∧
        Real.tanh (βx * (J * m3 + h)) = m3 ∧
        βx * J * (1 - m1 ^ 2) < 1 ∧
        1 < βx * J * (1 - m2 ^ 2) ∧
        βx * J * (1 - m3 ^ 2) < 1) ∧
    (∀ h m : ℝ, hc < h → -1 < m → m < 1 →
      Real.tanh (βx * (J * m + h)) = m → mp < m) := by
  dsimp only
  set mp := foldPoint βx J with hmp_def
  set hc := criticalBias βx J with hhc_def
  have hβJ_pos : 0 < βx * J := mul_pos hβ hJ
  have hinv_lt : 1 / (βx * J) < 1 := (div_lt_one hβJ_pos).mpr hsup
  have hinv_pos : 0 < 1 / (βx * J) := one_div_pos.mpr hβJ_pos
  have hrad_pos : 0 < 1 - 1 / (βx * J) := by linarith
  have hmp_pos : 0 < mp := Real.sqrt_pos.mpr hrad_pos
  have hmp_sq : mp ^ 2 = 1 - 1 / (βx * J) := Real.sq_sqrt (le_of_lt hrad_pos)
  have hmp_lt1 : mp < 1 := by
    have hsq : mp ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith [sq_nonneg mp]
  have h1mmp : 1 - mp ^ 2 = 1 / (βx * J) := by linarith
  have hfold_deriv : 1 / (βx * (1 - mp ^ 2)) - J = 0 := by
    rw [h1mmp]
    have hβne : βx ≠ 0 := ne_of_gt hβ
    have hJne : J ≠ 0 := ne_of_gt hJ
    field_simp [hβne, hJne]
    ring
  have hanti_mid : StrictAntiOn (invBias βx J) (Set.Icc (-mp) mp) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (-mp) mp)
    · exact (continuousOn_invBias βx J hβ).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · intro x hx
      rw [interior_Icc] at hx
      have hx_oo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [(hasDerivAt_invBias βx J x hβ hx_oo.1 hx_oo.2).deriv]
      have hxsq : x ^ 2 < mp ^ 2 := by nlinarith [hx.1, hx.2]
      have h1mx : 1 / (βx * J) < 1 - x ^ 2 := by linarith
      have hden : 0 < βx * (1 - x ^ 2) := mul_pos hβ (by linarith)
      have hmul1 : 1 < (1 - x ^ 2) * (βx * J) := (div_lt_iff₀ hβJ_pos).mp h1mx
      have hlt : 1 / (βx * (1 - x ^ 2)) < J := (div_lt_iff₀ hden).mpr (by linarith)
      linarith
  have hinv_zero : invBias βx J 0 = 0 := by
    unfold invBias
    simp
  have hhc_pos : 0 < hc := by
    have hlt : invBias βx J mp < invBias βx J 0 :=
      hanti_mid ⟨by linarith, le_of_lt hmp_pos⟩ ⟨by linarith, le_rfl⟩ hmp_pos
    rw [hinv_zero] at hlt
    rw [hhc_def, criticalBias, ← hmp_def]
    linarith
  have hinv_neg_mp : invBias βx J (-mp) = hc := by
    rw [invBias_neg βx J mp (by linarith) hmp_lt1]
    rfl
  have hinv_pos_mp : invBias βx J mp = -hc := by
    rw [hhc_def, criticalBias, ← hmp_def, neg_neg]
  have hmono_left : StrictMonoOn (invBias βx J) (Set.Ioc (-1 : ℝ) (-mp)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc (-1 : ℝ) (-mp))
    · exact (continuousOn_invBias βx J hβ).mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    · intro x hx
      rw [interior_Ioc] at hx
      have hx_oo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      rw [(hasDerivAt_invBias βx J x hβ hx_oo.1 hx_oo.2).deriv]
      have hxsq : mp ^ 2 < x ^ 2 := by nlinarith [hx.2]
      have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h1mx_lt : 1 - x ^ 2 < 1 / (βx * J) := by linarith
      have hden : 0 < βx * (1 - x ^ 2) := mul_pos hβ h1mx_pos
      have hmul1 : (1 - x ^ 2) * (βx * J) < 1 := (lt_div_iff₀ hβJ_pos).mp h1mx_lt
      have hgt : J < 1 / (βx * (1 - x ^ 2)) := (lt_div_iff₀ hden).mpr (by linarith)
      linarith
  refine ⟨hmp_pos, hmp_lt1, hfold_deriv, hhc_pos, ?_, ?_⟩
  · -- Three distinct fixed points for |h| < hc
    intro h hh
    have hh_lo : -hc < h := (abs_lt.mp hh).1
    have hh_hi : h < hc := (abs_lt.mp hh).2
    -- Middle unstable fixed point m2 ∈ (-mp, mp)
    have hcont_mid : ContinuousOn (invBias βx J) (Set.Icc (-mp) mp) :=
      (continuousOn_invBias βx J hβ).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hmem_mid : h ∈ Set.Icc (invBias βx J mp) (invBias βx J (-mp)) := by
      rw [hinv_pos_mp, hinv_neg_mp]
      exact ⟨le_of_lt hh_lo, le_of_lt hh_hi⟩
    obtain ⟨m2, hm2_icc, hm2_eq⟩ :=
      intermediate_value_Icc' (by linarith : -mp ≤ mp) hcont_mid hmem_mid
    have hm2_gt : -mp < m2 := by
      rcases lt_or_eq_of_le hm2_icc.1 with hlt | rfl
      · exact hlt
      · exfalso; linarith [hinv_neg_mp]
    have hm2_lt : m2 < mp := by
      rcases lt_or_eq_of_le hm2_icc.2 with hlt | rfl
      · exact hlt
      · exfalso; linarith [hinv_pos_mp]
    -- Explicit upper test point mhi ∈ (mp, 1) with invBias βx J mhi > |h| + 1
    let A : ℝ := J + |h| + 1
    let E : ℝ := Real.exp (2 * βx * A)
    let mhi : ℝ := (E - 1) / (E + 1)
    have hE_gt1 : 1 < E := by
      have hA_pos : 0 < A := by positivity
      exact Real.one_lt_exp_iff.mpr (by positivity)
    have hmhi_pos : 0 < mhi := div_pos (by linarith) (by linarith)
    have hmhi_lt1 : mhi < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hmhi_inv : invBias βx J mhi = A - J * mhi := by
      unfold invBias
      have hratio : (1 + mhi) / (1 - mhi) = E := by
        dsimp only [mhi]
        have hden : E + 1 ≠ 0 := by linarith
        field_simp [hden]
        ring
      rw [hratio]
      dsimp only [E]
      rw [Real.log_exp]
      have hβne : βx ≠ 0 := ne_of_gt hβ
      field_simp [hβne]
    have hmhi_val_gt : |h| + 1 < invBias βx J mhi := by
      rw [hmhi_inv]
      dsimp only [A]
      nlinarith
    have hmhi_gt_mp : mp < mhi := by
      by_contra hle
      push Not at hle
      have hval_le : invBias βx J mhi ≤ invBias βx J 0 :=
        hanti_mid.antitoneOn ⟨by linarith, le_of_lt hmp_pos⟩ ⟨by linarith, hle⟩ (le_of_lt hmhi_pos)
      rw [hinv_zero] at hval_le
      linarith [abs_nonneg h]
    -- Upper stable fixed point m3 ∈ (mp, 1)
    have hcont_hi : ContinuousOn (invBias βx J) (Set.Icc mp mhi) :=
      (continuousOn_invBias βx J hβ).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hmem_hi : h ∈ Set.Icc (invBias βx J mp) (invBias βx J mhi) := by
      rw [hinv_pos_mp]
      exact ⟨le_of_lt hh_lo, le_of_lt (lt_trans (by linarith [le_abs_self h]) hmhi_val_gt)⟩
    obtain ⟨m3, hm3_icc, hm3_eq⟩ :=
      intermediate_value_Icc (le_of_lt hmhi_gt_mp) hcont_hi hmem_hi
    have hm3_gt : mp < m3 := by
      rcases lt_or_eq_of_le hm3_icc.1 with hlt | rfl
      · exact hlt
      · exfalso; linarith [hinv_pos_mp]
    have hm3_lt1 : m3 < 1 := lt_of_le_of_lt hm3_icc.2 hmhi_lt1
    -- Lower stable fixed point m1 ∈ (-1, -mp)
    have hcont_lo : ContinuousOn (invBias βx J) (Set.Icc (-mhi) (-mp)) :=
      (continuousOn_invBias βx J hβ).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hinv_neg_mhi : invBias βx J (-mhi) < -(|h| + 1) := by
      rw [invBias_neg βx J mhi (by linarith) hmhi_lt1]
      linarith
    have hmem_lo : h ∈ Set.Icc (invBias βx J (-mhi)) (invBias βx J (-mp)) := by
      rw [hinv_neg_mp]
      exact ⟨le_of_lt (lt_trans hinv_neg_mhi (by linarith [neg_abs_le h])), le_of_lt hh_hi⟩
    obtain ⟨m1, hm1_icc, hm1_eq⟩ :=
      intermediate_value_Icc (by linarith : -mhi ≤ -mp) hcont_lo hmem_lo
    have hm1_lt : m1 < -mp := by
      rcases lt_or_eq_of_le hm1_icc.2 with hlt | rfl
      · exact hlt
      · exfalso; linarith [hinv_neg_mp]
    have hm1_gt : -1 < m1 := by linarith [hm1_icc.1]
    have hstab1 : βx * J * (1 - m1 ^ 2) < 1 := by
      have hsq : mp ^ 2 < m1 ^ 2 := by nlinarith only [hm1_lt, hmp_pos]
      have h1m : 1 - m1 ^ 2 < 1 / (βx * J) := by linarith only [hsq, h1mmp]
      have hmul := (lt_div_iff₀ hβJ_pos).mp h1m
      linarith only [hmul]
    have hunstab2 : 1 < βx * J * (1 - m2 ^ 2) := by
      have hsq : m2 ^ 2 < mp ^ 2 := by nlinarith only [hm2_gt, hm2_lt]
      have h1m : 1 / (βx * J) < 1 - m2 ^ 2 := by linarith only [hsq, h1mmp]
      have hmul := (div_lt_iff₀ hβJ_pos).mp h1m
      linarith only [hmul]
    have hstab3 : βx * J * (1 - m3 ^ 2) < 1 := by
      have hsq : mp ^ 2 < m3 ^ 2 := by nlinarith only [hm3_gt, hmp_pos]
      have h1m : 1 - m3 ^ 2 < 1 / (βx * J) := by linarith only [hsq, h1mmp]
      have hmul := (lt_div_iff₀ hβJ_pos).mp h1m
      linarith only [hmul]
    exact ⟨m1, m2, m3, hm1_gt, hm1_lt, hm2_gt, hm2_lt, hm3_gt, hm3_lt1,
      (invBias_iff_fp βx J m1 h hβ hm1_gt (by linarith)).mpr hm1_eq.symm,
      (invBias_iff_fp βx J m2 h hβ (by linarith) (by linarith)).mpr hm2_eq.symm,
      (invBias_iff_fp βx J m3 h hβ (by linarith) hm3_lt1).mpr hm3_eq.symm,
      hstab1, hunstab2, hstab3⟩
  · -- Annihilation for h > hc: every fixed point must lie in (mp, 1)
    intro h m hh hm1 hm2 hfp
    have heq := (invBias_iff_fp βx J m h hβ hm1 hm2).mp hfp
    by_contra hle
    push Not at hle
    by_cases hneg : m ≤ -mp
    · have hval : invBias βx J m ≤ invBias βx J (-mp) :=
        hmono_left.monotoneOn ⟨hm1, hneg⟩ ⟨by linarith, le_rfl⟩ hneg
      linarith [hinv_neg_mp]
    · push Not at hneg
      have hval : invBias βx J m ≤ invBias βx J (-mp) :=
        hanti_mid.antitoneOn ⟨le_rfl, by linarith⟩ ⟨le_of_lt hneg, hle⟩ (le_of_lt hneg)
      linarith [hinv_neg_mp]

/-- Theorem 3: Quenched-slow fast-subsystem saddle-node bifurcation dichotomy, coexistence of two
    stable attractors for `|h| < h_c`, annihilation for `|h| > h_c`, and the two-sided apical-dendrite
    gain window at `β_x = 2` (Eqs. 1 & 3, Secs. 3.1 & 3.4). -/
theorem solution_quenched_fast_bifurcation_and_apical_gain_window :
    TargetQuenchedFastBifurcationAndApicalGainWindow := by
  refine ⟨invBias_iff_fp, hasDerivAt_invBias, ?_, supercritical_coexistence_and_annihilation, ?_⟩
  · intro βx J hβ hJ hsub
    have hmono := invBias_strictMono_subcritical βx J hβ hJ hsub
    refine ⟨hmono, ?_⟩
    intro h m1 m2 hm1l hm1u hm2l hm2u hfp1 hfp2
    have h1 := (invBias_iff_fp βx J m1 h hβ hm1l hm1u).mp hfp1
    have h2 := (invBias_iff_fp βx J m2 h hβ hm2l hm2u).mp hfp2
    exact hmono.injOn ⟨hm1l, hm1u⟩ ⟨hm2l, hm2u⟩ (by linarith)
  · -- Two-sided apical-dendrite gain window at βx = 2
    have hfp1 : foldPoint 2 (25 / 18) = 4 / 5 := by
      unfold foldPoint
      have h : (1 : ℝ) - 1 / (2 * (25 / 18)) = (4 / 5) ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num)]
    have hcb1 : criticalBias 2 (25 / 18) = 10 / 9 - (1 / 2) * Real.log 3 := by
      unfold criticalBias invBias
      rw [hfp1]
      have hratio : (1 + (4 : ℝ) / 5) / (1 - (4 : ℝ) / 5) = 3 ^ 2 := by norm_num
      rw [hratio, Real.log_pow]
      push_cast
      ring
    have hlog3_gt : 2 / 9 < Real.log 3 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h1 : Real.exp (2 / 9) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith [Real.exp_one_lt_d9]
    have hlog3_lt : Real.log 3 < 20 / 9 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h2 : Real.exp 2 < Real.exp (20 / 9) := Real.exp_lt_exp.mpr (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        have : (2 : ℝ) = 1 + 1 := by norm_num
        rw [this, Real.exp_add]
      have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    have hfp2 : foldPoint 2 (289 / 128) = 15 / 17 := by
      unfold foldPoint
      have h : (1 : ℝ) - 1 / (2 * (289 / 128)) = (15 / 17) ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num)]
    have hcb2 : criticalBias 2 (289 / 128) = 255 / 128 - Real.log 2 := by
      unfold criticalBias invBias
      rw [hfp2]
      have hratio : (1 + (15 : ℝ) / 17) / (1 - (15 : ℝ) / 17) = 2 ^ 4 := by norm_num
      rw [hratio, Real.log_pow]
      push_cast
      ring
    have hcb2_gt1 : 1 < criticalBias 2 (289 / 128) := by
      rw [hcb2]
      linarith [Real.log_two_lt_d9]
    refine ⟨hfp1, hcb1, by rw [hcb1]; linarith, by rw [hcb1]; linarith,
      hfp2, hcb2, hcb2_gt1, ?_⟩
    intro r
    exact lt_trans (Real.abs_tanh_lt_one r) hcb2_gt1

/-- Theorem 4: Binary initialization on the unit sphere, exact Eq. (4) row-norm ODE, continuous-time
    unit-sphere invariance, and Cauchy-Schwarz on-sphere alignment ascent (Sec. 2.1-2.2, Eq. 4). -/
theorem solution_learning_sphere_invariance_and_alignment_ascent :
    TargetLearningSphereInvarianceAndAlignmentAscent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Section 2.1 binary initialization lies identically on unit sphere W_i = 1
    intro N s hN hs
    dsimp only
    intro i
    unfold rowSqNorm
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hsum : (∑ j ∈ Finset.univ.erase i,
        ((if i = j then (0 : ℝ) else s i j / Real.sqrt ((N : ℝ) - 1))) ^ 2) =
        ∑ _j ∈ Finset.univ.erase i, (1 / ((N : ℝ) - 1)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp only [hij, ↓reduceIte, div_pow, hs i j, Real.sq_sqrt (le_of_lt hNm1_pos)]
    simp only [Matrix.of_apply]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h1N : 1 ≤ N := by omega
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) h1N
    rw [hcast]
    field_simp [ne_of_gt hNm1_pos]
  · -- Part 2: Exact Footnote 1 row-norm derivative law
    intro N τsyn JX x ξ i hN hτ
    exact rowNormDeriv_formula τsyn JX x ξ i hN hτ
  · -- Part 3: Continuous-time invariance of the unit sphere W(0) = 1 => ∀ t, W(t) = 1
    intro W α hα hW hW0 t
    let A : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, α s
    have hA_deriv : ∀ u : ℝ, HasDerivAt A (α u) u := fun u =>
      intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable 0 u)
        (hα.stronglyMeasurableAtFilter _ _) hα.continuousAt
    let g : ℝ → ℝ := fun u => Real.exp (A u) * (W u - 1)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := by
      intro u
      have hexp : HasDerivAt (fun v => Real.exp (A v)) (Real.exp (A u) * α u) u :=
        (hA_deriv u).exp
      have hsub : HasDerivAt (fun v => W v - 1) (α u * (1 - W u)) u :=
        (hW u).sub_const 1
      have hprod := hexp.mul hsub
      refine hprod.congr_deriv ?_
      ring
    have hg_const : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
        (fun u => (hg_deriv u).deriv) t 0
    dsimp only [g] at hg_const
    rw [hW0, sub_self, mul_zero] at hg_const
    have hWsub : W t - 1 = 0 := (mul_eq_zero.mp hg_const).resolve_left (ne_of_gt (Real.exp_pos _))
    linarith
  · -- Part 4: Exact on-sphere Cauchy-Schwarz local-field alignment ascent
    intro N τsyn JX x ξ i hN hτ hξ hx hW1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hτ_ne : τsyn ≠ 0 := ne_of_gt hτ
    have hden_ne : (N : ℝ) * τsyn ≠ 0 := mul_ne_zero hN_ne hτ_ne
    have hξ_fac : ξ i * (ξ i - x i) = 1 - ξ i * x i := by
      rcases hξ with h | h <;> rw [h] <;> ring
    set u := localField JX x i
    have hid :
        τsyn * ξ i * (∑ j ∈ Finset.univ.erase i, x j * learningVelocity τsyn JX x ξ i j) =
          ((1 - ξ i * x i) / (N : ℝ)) *
            ((∑ j ∈ Finset.univ.erase i, (x j) ^ 2) - u ^ 2) := by
      have hsum :
          (∑ j ∈ Finset.univ.erase i, x j * learningVelocity τsyn JX x ξ i j) =
          ((ξ i - x i) / ((N : ℝ) * τsyn)) *
            ((∑ j ∈ Finset.univ.erase i, (x j) ^ 2) -
              u * (∑ j ∈ Finset.univ.erase i, JX i j * x j)) := by
        unfold learningVelocity
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [hji, ↓reduceIte]
        change x j * ((ξ i - x i) * (x j - u * JX i j) / ((N : ℝ) * τsyn)) = _
        field_simp [hden_ne]
      rw [hsum]
      change τsyn * ξ i * (((ξ i - x i) / ((N : ℝ) * τsyn)) *
        ((∑ j ∈ Finset.univ.erase i, (x j) ^ 2) - u * u)) = _
      have hcancel : τsyn * ξ i * ((ξ i - x i) / ((N : ℝ) * τsyn)) = (1 - ξ i * x i) / (N : ℝ) := by
        field_simp [hN_ne, hτ_ne]
        linarith
      rw [← mul_assoc, hcancel, sq]
    refine ⟨hid, ?_⟩
    rw [hid]
    have h1m_pos : 0 < 1 - ξ i * x i := by
      have hx_b := abs_lt.mp hx
      rcases hξ with h | h <;> rw [h] <;> linarith
    have hcs : u ^ 2 ≤ ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
      dsimp only [u]
      unfold localField
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun j => JX i j) x
      have hW : (∑ j ∈ Finset.univ.erase i, (JX i j) ^ 2) = 1 := hW1
      rw [hW, one_mul] at h
      exact h
    exact mul_nonneg (div_nonneg (le_of_lt h1m_pos) (le_of_lt hN_pos)) (by linarith)

/-- Theorem 5: Published-paper audit of Footnote 1 sign-reversal repulsion, forward-Euler sphere
    exit, and Section 3.4 / Discussion text errata. -/
theorem solution_footnote1_sign_reversal_and_errata_audit :
    TargetFootnote1SignReversalAndErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact sign dichotomy for Footnote 1
    intro N τsyn JX x ξ i hN hτ hξ hx hWne
    rw [rowNormDeriv_formula τsyn JX x ξ i hN hτ]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpref : 0 < 2 / ((N : ℝ) * τsyn) := div_pos (by norm_num) (mul_pos hN_pos hτ)
    have hsq_pos : 0 < (rowSqNorm JX i - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hWne)
    have h1m_pos : 0 < 1 - ξ i * x i := by
      have hx_b := abs_lt.mp hx
      rcases hξ with h | h <;> rw [h] <;> linarith
    have hsign_eq : (ξ i - x i) * localField JX x i = (1 - ξ i * x i) * (ξ i * localField JX x i) := by
      rcases hξ with h | h <;> rw [h] <;> ring
    have hrew : (rowSqNorm JX i - 1) *
        (2 / ((N : ℝ) * τsyn) * (ξ i - x i) * localField JX x i * (1 - rowSqNorm JX i)) =
        -(2 / ((N : ℝ) * τsyn)) * (rowSqNorm JX i - 1) ^ 2 *
          (1 - ξ i * x i) * (ξ i * localField JX x i) := by
      calc
        (rowSqNorm JX i - 1) *
            (2 / ((N : ℝ) * τsyn) * (ξ i - x i) * localField JX x i * (1 - rowSqNorm JX i))
            = -(2 / ((N : ℝ) * τsyn)) * (rowSqNorm JX i - 1) ^ 2 *
                ((ξ i - x i) * localField JX x i) := by ring
        _ = -(2 / ((N : ℝ) * τsyn)) * (rowSqNorm JX i - 1) ^ 2 *
              (1 - ξ i * x i) * (ξ i * localField JX x i) := by rw [hsign_eq]; ring
    rw [hrew]
    have hC_pos : 0 < (2 / ((N : ℝ) * τsyn)) * (rowSqNorm JX i - 1) ^ 2 * (1 - ξ i * x i) :=
      mul_pos (mul_pos hpref hsq_pos) h1m_pos
    constructor
    · intro hpos
      nlinarith
    · intro hneg
      nlinarith
  · -- Part 2: Explicit N = 100, τ_syn = 100 counterexample witness
    let i0 : Fin 100 := ⟨0, by decide⟩
    let j1 : Fin 100 := ⟨1, by decide⟩
    have hj1_ne : j1 ≠ i0 := by decide
    have hj1_mem : j1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩
    let r : ℝ := Real.sqrt (11 / 10)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    have hr_sq : r ^ 2 = 11 / 10 := Real.sq_sqrt (by norm_num)
    let JX : Matrix (Fin 100) (Fin 100) ℝ :=
      Matrix.of fun i j => if i = i0 ∧ j = j1 then r else 0
    let x : Fin 100 → ℝ := fun j => if j = j1 then -1 / r else 0
    let ξ : Fin 100 → ℝ := fun _ => 1
    have hx0 : x i0 = 0 := by
      dsimp only [x]
      have : i0 ≠ j1 := Ne.symm hj1_ne
      simp [this]
    have hlocal : localField JX x i0 = -1 := by
      unfold localField
      rw [← Finset.add_sum_erase _ _ hj1_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase i0).erase j1, JX i0 k * x k = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k hk
        have hkj : k ≠ j1 := (Finset.mem_erase.mp hk).1
        dsimp only [JX, x]
        simp [hkj]
      rw [hrest, add_zero]
      dsimp only [JX, x]
      simp only [Matrix.of_apply, and_self, ↓reduceIte]
      field_simp [ne_of_gt hr_pos]
    have hW : rowSqNorm JX i0 = 11 / 10 := by
      unfold rowSqNorm
      rw [← Finset.add_sum_erase _ _ hj1_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase i0).erase j1, (JX i0 k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k hk
        have hkj : k ≠ j1 := (Finset.mem_erase.mp hk).1
        dsimp only [JX]
        simp [hkj]
      rw [hrest, add_zero]
      dsimp only [JX]
      simp only [Matrix.of_apply, and_self, ↓reduceIte]
      exact hr_sq
    have hderiv : rowNormDeriv 100 JX x ξ i0 = 1 / 50000 := by
      rw [rowNormDeriv_formula 100 JX x ξ i0 (by decide) (by norm_num), hx0, hlocal, hW]
      dsimp only [ξ]
      norm_num
    exact ⟨JX, x, ξ, i0, rfl, hx0, hlocal, hW, hderiv, by rw [hderiv]; norm_num⟩
  · -- Part 3: Exact Forward-Euler exit identity from the unit sphere
    intro N h τsyn JX x ξ i hN hτ hh hW1
    have hcross : rowNormDeriv τsyn JX x ξ i = 0 := by
      rw [rowNormDeriv_formula τsyn JX x ξ i hN hτ, hW1]
      ring
    have hexpand : rowSqNorm (eulerStep h τsyn JX x ξ) i =
        1 + h ^ 2 * (∑ j ∈ Finset.univ.erase i, (learningVelocity τsyn JX x ξ i j) ^ 2) := by
      unfold rowSqNorm eulerStep
      simp only [Matrix.of_apply]
      have hsplit :
          (∑ j ∈ Finset.univ.erase i, (JX i j + h * learningVelocity τsyn JX x ξ i j) ^ 2) =
          (∑ j ∈ Finset.univ.erase i, (JX i j) ^ 2) +
          h * (∑ j ∈ Finset.univ.erase i, 2 * JX i j * learningVelocity τsyn JX x ξ i j) +
          h ^ 2 * (∑ j ∈ Finset.univ.erase i, (learningVelocity τsyn JX x ξ i j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      rw [hsplit]
      change rowSqNorm JX i + h * rowNormDeriv τsyn JX x ξ i +
          h ^ 2 * (∑ j ∈ Finset.univ.erase i, (learningVelocity τsyn JX x ξ i j) ^ 2) = _
      rw [hW1, hcross, mul_zero, add_zero]
    refine ⟨hexpand, ?_, ?_⟩
    · rw [hexpand]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (learningVelocity τsyn JX x ξ i j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      nlinarith [sq_nonneg h]
    · rintro ⟨j, hj, hvne⟩
      rw [hexpand]
      have hterm_pos : 0 < (learningVelocity τsyn JX x ξ i j) ^ 2 := sq_pos_of_ne_zero hvne
      have hsum_pos : 0 < ∑ k ∈ Finset.univ.erase i, (learningVelocity τsyn JX x ξ i k) ^ 2 :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun k _ => sq_nonneg _) hj)
      have hsq_pos : 0 < h ^ 2 := sq_pos_of_ne_zero (ne_of_gt hh)
      nlinarith
  · -- Part 4: Sec. 3.4 timescale ordering and Sec. 4 Hebbian index transposition witness
    exact ⟨by norm_num, rfl, ⟨1, -1, 1, 1, Or.inl rfl, Or.inr rfl, by norm_num⟩⟩

end BioProblems.Proofs.MultipleTimescaleRNNBifurcation
