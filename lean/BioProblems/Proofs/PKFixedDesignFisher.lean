import BioProblems.Statements.PKFixedDesignFisher

open BioProblems.Statements.PKFixedDesignFisher

namespace BioProblems.Proofs.PKFixedDesignFisher

noncomputable section

open Filter Topology Matrix

theorem solution_scaling : TargetScaling := by
  intro n p hp J
  have h (v : ℝ) : (fisher J v).det = (v⁻¹)^p * (J.transpose * J).det := by
    rw [fisher, det_smul, Fintype.card_fin]
  refine ⟨h, ?_⟩
  simp only [h]
  constructor
  · intro ht
    by_contra! hle
    obtain ⟨v, hv, hpos⟩ := ((self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
      |> Filter.eventually_mem_set.mpr |>.and (ht.eventually (eventually_gt_atTop 0))).exists
    change 0 < v at hv
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (v⁻¹)^p) hle)) hpos
  · intro hd
    exact ((tendsto_pow_atTop hp).comp tendsto_inv_nhdsGT_zero).atTop_mul_const hd

theorem solution_design : TargetDesign := by
  have gram (s t u v : ℝ) : (fisher (design s t u) v).det =
      (v⁻¹)^2 * ((basis s - basis t)^2 + (basis s - basis u)^2 + (basis t - basis u)^2) := by
    rw [fisher, det_smul, Fintype.card_fin, det_fin_two]
    simp [design, Matrix.mul_apply, Fin.sum_univ_succ]
    left
    ring
  refine ⟨?_, gram, ?_⟩
  · intro a b c d heq
    have h1 := heq 1 (by norm_num)
    have h4 := heq 4 (by norm_num)
    norm_num [response, basis] at h1 h4
    constructor <;> linarith
  · intro v _
    rw [gram, gram]
    norm_num [basis, div_eq_mul_inv, inv_pow]
    ring

theorem solution_sensitivity (a b t : ℝ) :
    HasDerivAt (fun u => response u b t) 1 a ∧
    HasDerivAt (fun u => response a u t) (basis t) b := by
  constructor
  · exact (hasDerivAt_id' a).add_const _
  · simpa [response] using (((hasDerivAt_id' b).mul_const (basis t)).const_add a)

end

end BioProblems.Proofs.PKFixedDesignFisher
