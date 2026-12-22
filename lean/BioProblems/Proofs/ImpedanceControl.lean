import BioProblems.Statements.ImpedanceControl
open BioProblems.Statements.ImpedanceControl

namespace BioProblems.Proofs.ImpedanceControl

/- arXiv:1809.05936 · Problem J, V_R, weak formulation and Theorems on existence and differentiability · https://arxiv.org/src/1809.05936 -/
theorem solution_coercive (x y : ℝ) : (x^2+y^2)/2 ≤ form x y x y := by
  unfold form
  nlinarith [sq_nonneg (x+y)]

theorem solution_wrong_slot :
    form (2/3) 0 0 1 = 0 ∧ form 0 1 (2/3) 0 ≠ 0 := by norm_num [form]

theorem solution_normalization : (-1:ℝ)/3-2/3 = -1 ∧ (1:ℝ)/3+2/3 = 1 := by norm_num

theorem solution_energy (a b m : ℝ) (hm : 0 < m) (hb : 0 ≤ b)
    (ha : m*b^2 ≤ a*b) : b = 0 ∨ b ≤ a/m := by
  rcases hb.eq_or_lt with h|h
  · exact Or.inl h.symm
  right
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right _ h
  nlinarith

theorem solution_remainder (r l e β d h : ℝ) :
    (r+l+e)^2 + β*(d+h)^2 - (r^2 + β*d^2) - 2*(r*l+β*d*h)
     = 2*r*e+(l+e)^2+β*h^2 := by ring

theorem solution_minimizing_limit (J m : ℝ) (hl : m ≤ J)
    (ha : ∀ ε : ℝ, 0 < ε → J ≤ m+ε) : J = m := by
  by_contra h
  have hx : m < J := lt_of_le_of_ne hl (Ne.symm h)
  linarith [ha ((J-m)/2) (by linarith)]

theorem solution_empty_ball (x μ R : ℝ) (hx : μ ≤ x) (hR : x ≤ R)
    (h : R < μ) : False := by linarith

theorem solution_scaling_obstruction (C : ℝ) (hc : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ C*t^2 < t := by
  refine ⟨1/(2*C), by positivity, ?_⟩
  field_simp
  linarith

theorem solution_extension (r : ℝ) (hr : 0 < r) (hs : r < 1) :
    1/r^2 < 1/r^4 := by
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_lt_mul_of_pos_right (show r^2 < 1 by nlinarith) (sq_pos_of_pos hr)]

theorem solution_noncompact {E : Type*} [MetricSpace E] (x : ℕ → E)
    (h : ∀ i j : ℕ, i ≠ j → 1 ≤ dist (x i) (x j)) (φ : ℕ → ℕ) (hs : StrictMono φ) :
    ¬ CauchySeq (x ∘ φ) := by
  intro hc
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc 1 (by norm_num)
  exact (not_lt_of_ge (h _ _ (hs (Nat.lt_succ_self N)).ne)) (hN N le_rfl (N+1) (Nat.le_succ _))

end BioProblems.Proofs.ImpedanceControl
