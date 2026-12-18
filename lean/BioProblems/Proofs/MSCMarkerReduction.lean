import BioProblems.Statements.MSCMarkerReduction

open BioProblems.Statements.MSCMarkerReduction

namespace BioProblems.Proofs.MSCMarkerReduction

noncomputable section

theorem solution_marker : TargetMarker := by
  intro k d p u q m hk hd hu hq
  have hD : 0 < 1+u+q := by positivity
  have e : rate k d p u q (reduced k d q u q) = k*(p-q)/(1+u+q) := by
    unfold rate reduced
    field_simp
  refine ⟨?_, e, ?_, ?_⟩
  · have he : reduced k d p u q = (k*p/(1+u+q))/d := by
      unfold reduced
      ring
    rw [rate, sub_eq_zero, he, eq_div_iff hd.ne', mul_comm m d, eq_comm]
  · rw [e, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
    simp [hk.ne', hD.ne']
  · intro h
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h hD) (by positivity)

theorem solution_coupling : TargetCoupling := by
  intro a y k d K ha hk hd hK h n hn
  have hy : y = k*a/d := (eq_div_iff hd.ne').mpr (by linarith)
  have hy' : 0 < y := by rw [hy]; positivity
  constructor
  · rw [← mul_pow, hy]
    congr 1
    ring
  · rw [pow_left_inj₀ (by positivity : 0 ≤ y/K) (by positivity : 0 ≤ a/K) hn,
        div_left_inj' hK.ne']
    constructor
    · intro he
      rw [he] at h
      exact mul_right_cancel₀ ha.ne' (sub_eq_zero.mp h)
    · intro he
      rw [he] at h
      exact mul_left_cancel₀ hd.ne' (sub_eq_zero.mp h).symm

/-- For a positive SAA state, consistency of even one reduced marker
with both displayed rate equations forces k₅=d₂. -/
theorem solution_joint_consistency (A Y k₅ d₂ K k d u : ℝ)
    (hA : 0 < A) (hk₅ : 0 < k₅) (hd₂ : 0 < d₂) (hK : 0 < K)
    (hk : 0 < k) (hd : 0 < d) (hu : 0 ≤ u) (hy : k₅*A-d₂*Y = 0)
    (n : ℕ) (hn : n ≠ 0) :
    (rate k d ((A/K)^n) u ((Y/K)^n) (reduced k d ((Y/K)^n) u ((Y/K)^n)) = 0 ↔
      k₅ = d₂) := by
  have hY : Y = k₅*A/d₂ := (eq_div_iff hd₂.ne').mpr (by linarith)
  have hYp : 0 < Y := by rw [hY]; positivity
  have h := solution_marker k d ((A/K)^n) u ((Y/K)^n) 0 hk hd hu (by positivity)
  rw [h.2.2.1, eq_comm]
  exact (solution_coupling A Y k₅ d₂ K hA hk₅ hd₂ hK hy n hn).2

end

end BioProblems.Proofs.MSCMarkerReduction
