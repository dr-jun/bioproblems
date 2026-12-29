import BioProblems.Statements.HierarchicalGraphDrugSynergyAttention

/-!
# Formal Proofs for Interpreting Drug Combination Synergism via Attention-Based Hierarchical Graph Pooling

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and the
verbatim published `Eq. (2)` norm-exponent erratum (`||p||^{1/2} ||H_i||^{1/2}`) for Dong, Zhang,
Chen, Payne, and Li (2023, *Cancers* 15(17):4210, `PMC10486573.xml` & `arXiv:2209.09245`).
-/

namespace BioProblems.HierarchicalGraphDrugSynergyAttention

noncomputable section

open Finset

/-! ### Suite 1: Random-Walk Graph Convolution Row-Stochasticity & `L_infty` Contraction (`Eq. 1`) -/

theorem solution_random_walk_gcn_row_stochastic_and_contraction :
    (∀ {n : ℕ} (a : Fin n → Fin n → ℝ) (i : Fin n),
      0 < ∑ k : Fin n, a i k →
      ∑ j : Fin n, rwNormEntry a i j = 1) ∧
    (∀ {n : ℕ} (a : Fin n → Fin n → ℝ) (c : ℝ) (i : Fin n),
      0 < ∑ k : Fin n, a i k →
      rwPropagate a (fun _ => c) i = c) ∧
    (∀ {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 ≤ a i j) → 0 < ∑ k : Fin n, a i k → (∀ j, |x j| ≤ M) →
      |rwPropagate a x i| ≤ M) := by
  have hrow : ∀ {n : ℕ} (a : Fin n → Fin n → ℝ) (i : Fin n),
      0 < ∑ k : Fin n, a i k → ∑ j : Fin n, rwNormEntry a i j = 1 := by
    intro n a i hdeg
    unfold rwNormEntry
    rw [← Finset.sum_div, div_self (ne_of_gt hdeg)]
  refine ⟨hrow, ?_, ?_⟩
  · intro n a c i hdeg
    unfold rwPropagate
    rw [← Finset.sum_mul, hrow a i hdeg, one_mul]
  · intro n a x M i ha hdeg hM
    unfold rwPropagate
    have hnonneg : ∀ j : Fin n, 0 ≤ rwNormEntry a i j := fun j =>
      div_nonneg (ha j) (le_of_lt hdeg)
    calc |∑ j : Fin n, rwNormEntry a i j * x j|
        ≤ ∑ j : Fin n, |rwNormEntry a i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, rwNormEntry a i j * |x j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hnonneg j)]
      _ ≤ ∑ j : Fin n, rwNormEntry a i j * M := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (hnonneg j)
      _ = M := by
          rw [← Finset.sum_mul, hrow a i hdeg, one_mul]

/-! ### Suite 2: Corrected Cosine-Similarity Attention Scale-Invariance & Cauchy-Schwarz Bound (`Eq. 2`) -/

theorem solution_corrected_attention_scale_invariance_and_bound :
    (∀ {d : ℕ} (p h : Fin d → ℝ),
      (dotProd p h) ^ 2 ≤ sqNorm p * sqNorm h) ∧
    (∀ {d : ℕ} (p h : Fin d → ℝ), 0 < sqNorm p → 0 < sqNorm h →
      |attCorrected p h| ≤ 1) ∧
    (∀ {d : ℕ} (p h : Fin d → ℝ) (lam mu : ℝ), 0 < lam → 0 < mu →
      attCorrected (fun k => lam * p k) (fun k => mu * h k) = attCorrected p h) ∧
    (∀ {d : ℕ} (p : Fin d → ℝ), 0 < sqNorm p →
      attCorrected p p = 1) := by
  have hcs : ∀ {d : ℕ} (p h : Fin d → ℝ), (dotProd p h) ^ 2 ≤ sqNorm p * sqNorm h := by
    intro d p h
    unfold dotProd sqNorm
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p h
  refine ⟨hcs, ?_, ?_, ?_⟩
  · intro d p h hp hh
    unfold attCorrected l2Norm
    have hnp : 0 < Real.sqrt (sqNorm p) := Real.sqrt_pos.mpr hp
    have hnh : 0 < Real.sqrt (sqNorm h) := Real.sqrt_pos.mpr hh
    have hden : 0 < Real.sqrt (sqNorm p) * Real.sqrt (sqNorm h) := mul_pos hnp hnh
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hsq : |dotProd p h| ^ 2 ≤ (Real.sqrt (sqNorm p) * Real.sqrt (sqNorm h)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hp), Real.sq_sqrt (le_of_lt hh)]
      exact hcs p h
    nlinarith [abs_nonneg (dotProd p h)]
  · intro d p h lam mu hlam hmu
    unfold attCorrected dotProd l2Norm sqNorm
    have hdot : ∑ k : Fin d, lam * p k * (mu * h k) = (lam * mu) * ∑ k : Fin d, p k * h k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hsp : ∑ k : Fin d, (lam * p k) ^ 2 = lam ^ 2 * ∑ k : Fin d, (p k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hsh : ∑ k : Fin d, (mu * h k) ^ 2 = mu ^ 2 * ∑ k : Fin d, (h k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdot, hsp, hsh, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_mul (sq_nonneg mu),
      Real.sqrt_sq (le_of_lt hlam), Real.sqrt_sq (le_of_lt hmu)]
    have hlm : lam * mu ≠ 0 := ne_of_gt (mul_pos hlam hmu)
    calc (lam * mu * ∑ k : Fin d, p k * h k) /
          (lam * Real.sqrt (∑ k : Fin d, p k ^ 2) * (mu * Real.sqrt (∑ k : Fin d, h k ^ 2)))
        = (lam * mu * ∑ k : Fin d, p k * h k) /
          (lam * mu * (Real.sqrt (∑ k : Fin d, p k ^ 2) * Real.sqrt (∑ k : Fin d, h k ^ 2))) := by
            congr 1; ring
      _ = (∑ k : Fin d, p k * h k) /
          (Real.sqrt (∑ k : Fin d, p k ^ 2) * Real.sqrt (∑ k : Fin d, h k ^ 2)) :=
            mul_div_mul_left _ _ hlm
  · intro d p hp
    unfold attCorrected dotProd l2Norm sqNorm at *
    have hEq : ∑ k : Fin d, p k * p k = ∑ k : Fin d, (p k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hEq, Real.mul_self_sqrt (le_of_lt hp), div_self (ne_of_gt hp)]

/-! ### Suite 3: ReLU-MLP Edge Weight Nonnegativity & Positive Homogeneity (`Eq. 4`) -/

theorem solution_relu_edge_nonnegativity_and_homogeneity :
    (∀ z : ℝ, 0 ≤ reluEdge z ∧ z ≤ reluEdge z) ∧
    (∀ z : ℝ, reluEdge z = 0 ↔ z ≤ 0) ∧
    (∀ lam z : ℝ, 0 ≤ lam → reluEdge (lam * z) = lam * reluEdge z) := by
  refine ⟨fun z => ⟨le_max_left _ _, le_max_right _ _⟩, ?_, ?_⟩
  · intro z
    unfold reluEdge
    constructor
    · intro h; linarith [le_max_right (0 : ℝ) z]
    · intro hz; exact max_eq_left hz
  · intro lam z hlam
    unfold reluEdge
    by_cases hz : 0 ≤ z
    · rw [max_eq_right hz, max_eq_right (mul_nonneg hlam hz)]
    · have hz' : z < 0 := not_le.mp hz
      rw [max_eq_left (le_of_lt hz'), mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hlam (le_of_lt hz'))]

/-! ### Suite 4: Bilinear Synergy Decoder Symmetry, PSD & Cauchy-Schwarz Bound (`Eq. 6`) -/

theorem solution_bilinear_synergy_symmetry_psd_and_cauchy_schwarz :
    (∀ {m d : ℕ} (D : Fin m → Fin d → ℝ) (u1 u2 : Fin d → ℝ),
      bilinearSynergy D u1 u2 = bilinearSynergy D u2 u1) ∧
    (∀ {m d : ℕ} (D : Fin m → Fin d → ℝ) (u : Fin d → ℝ),
      0 ≤ bilinearSynergy D u u) ∧
    (∀ {m d : ℕ} (D : Fin m → Fin d → ℝ) (u1 u2 v : Fin d → ℝ) (a b : ℝ),
      bilinearSynergy D (fun j => a * u1 j + b * u2 j) v =
        a * bilinearSynergy D u1 v + b * bilinearSynergy D u2 v) ∧
    (∀ {m d : ℕ} (D : Fin m → Fin d → ℝ) (u1 u2 : Fin d → ℝ),
      (bilinearSynergy D u1 u2) ^ 2 ≤ bilinearSynergy D u1 u1 * bilinearSynergy D u2 u2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m d D u1 u2
    unfold bilinearSynergy
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro m d D u
    unfold bilinearSynergy
    exact Finset.sum_nonneg fun r _ => mul_self_nonneg _
  · intro m d D u1 u2 v a b
    unfold bilinearSynergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlin : ∑ j : Fin d, D r j * (a * u1 j + b * u2 j) =
        a * (∑ j : Fin d, D r j * u1 j) + b * (∑ j : Fin d, D r j * u2 j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin]; ring
  · intro m d D u1 u2
    unfold bilinearSynergy
    have h1 : ∀ r : Fin m, (∑ j : Fin d, D r j * u1 j) * (∑ j : Fin d, D r j * u1 j) =
        (∑ j : Fin d, D r j * u1 j) ^ 2 := fun r => by ring
    have h2 : ∀ r : Fin m, (∑ j : Fin d, D r j * u2 j) * (∑ j : Fin d, D r j * u2 j) =
        (∑ j : Fin d, D r j * u2 j) ^ 2 := fun r => by ring
    simp_rw [h1, h2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r => ∑ j : Fin d, D r j * u1 j)
      (fun r => ∑ j : Fin d, D r j * u2 j)

/-! ### Suite 5: Verbatim Published `Eq. (2)` Norm-Exponent Erratum (`PMC10486573.xml` & `arXiv:2209.09245`) -/

theorem solution_verbatim_erratum_eq2_norm_sqrt_failure :
    -- Scaling anomaly: `attPrinted (lam * p) (mu * h) = sqrt(lam) * sqrt(mu) * attPrinted p h`
    (∀ {d : ℕ} (p h : Fin d → ℝ) (lam mu : ℝ), 0 < lam → 0 < mu →
      attPrinted (fun k => lam * p k) (fun k => mu * h k) =
        Real.sqrt lam * Real.sqrt mu * attPrinted p h) ∧
    -- Concrete counterexample: `p = h = ![4, 0]` gives printed `Att = 4 > 1`, whereas corrected `Att = 1`
    (attPrinted erratumVec erratumVec = 4 ∧
      (1 : ℝ) < attPrinted erratumVec erratumVec ∧
      attCorrected erratumVec erratumVec = 1) ∧
    -- Concrete sub-unit counterexample: `p = h = ![1/4, 0]` gives printed `Att = 1/4 != 1`
    (let v : Fin 2 → ℝ := fun k => (1 / 16 : ℝ) * erratumVec k
     attPrinted v v = 1 / 4 ∧ attPrinted v v ≠ 1 ∧ attCorrected v v = 1) := by
  have hscale : ∀ {d : ℕ} (p h : Fin d → ℝ) (lam mu : ℝ), 0 < lam → 0 < mu →
      attPrinted (fun k => lam * p k) (fun k => mu * h k) =
        Real.sqrt lam * Real.sqrt mu * attPrinted p h := by
    intro d p h lam mu hlam hmu
    unfold attPrinted dotProd l2Norm sqNorm
    have hdot : ∑ k : Fin d, lam * p k * (mu * h k) = (lam * mu) * ∑ k : Fin d, p k * h k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hsp : ∑ k : Fin d, (lam * p k) ^ 2 = lam ^ 2 * ∑ k : Fin d, (p k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hsh : ∑ k : Fin d, (mu * h k) ^ 2 = mu ^ 2 * ∑ k : Fin d, (h k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdot, hsp, hsh, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_mul (sq_nonneg mu),
      Real.sqrt_sq (le_of_lt hlam), Real.sqrt_sq (le_of_lt hmu),
      Real.sqrt_mul (le_of_lt hlam), Real.sqrt_mul (le_of_lt hmu)]
    set sl := Real.sqrt lam
    set sm := Real.sqrt mu
    set ap := Real.sqrt (Real.sqrt (∑ k : Fin d, p k ^ 2))
    set ah := Real.sqrt (Real.sqrt (∑ k : Fin d, h k ^ 2))
    set sdot := ∑ k : Fin d, p k * h k
    have hsl : sl ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
    have hsm : sm ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmu)
    have hll : lam = sl * sl := (Real.mul_self_sqrt (le_of_lt hlam)).symm
    have hmm : mu = sm * sm := (Real.mul_self_sqrt (le_of_lt hmu)).symm
    rw [hll, hmm]
    calc (sl * sl * (sm * sm) * sdot) / (sl * ap * (sm * ah))
        = (sl * sm * (sl * sm * sdot)) / (sl * sm * (ap * ah)) := by congr 1 <;> ring
      _ = (sl * sm * sdot) / (ap * ah) := mul_div_mul_left _ _ (mul_ne_zero hsl hsm)
      _ = sl * sm * (sdot / (ap * ah)) := by ring
  refine ⟨hscale, ⟨nonvacuous.2.2.2, by rw [nonvacuous.2.2.2]; norm_num, nonvacuous.2.2.1⟩, ?_⟩
  · dsimp only
    have hsc := hscale erratumVec erratumVec (1 / 16) (1 / 16) (by norm_num) (by norm_num)
    have hsr : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsr, nonvacuous.2.2.2] at hsc
    have hcor := solution_corrected_attention_scale_invariance_and_bound.2.2.1 erratumVec erratumVec
      (1 / 16) (1 / 16) (by norm_num) (by norm_num)
    rw [nonvacuous.2.2.1] at hcor
    refine ⟨by linarith, by linarith, hcor⟩

end

end BioProblems.HierarchicalGraphDrugSynergyAttention
