import BioProblems.Statements.SparseTreatment
open BioProblems.Statements.SparseTreatment

/- CP, ss1–ss5, F1–F4, A1–A6, gT, varin1–2, u1sparsity–u2sparsity, generalbound1–2 and spatial/full sparsity.
   https://arxiv.org/src/2005.02784 -/
namespace BioProblems.Proofs.SparseTreatment
noncomputable section

theorem solution_switch (k ν G : ℝ) (h : 0 < ν) : zeroTest k ν G ↔ G ≤ k := by
  constructor
  · intro hz
    by_contra! e
    have hp := div_pos (sub_pos.mpr e) h
    specialize hz _ hp
    have he := div_mul_cancel₀ (G-k) h.ne'
    nlinarith [congrArg (fun x : ℝ => x*((G-k)/ν)) he, mul_pos (sub_pos.mpr e) hp]
  · intro e r hr
    exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr e) hr.le)

theorem solution_group (G k ν r s : ℝ) (hn : 0 < ν) (h : ν*s = G-k) (ne : r ≠ s) :
    ν*s^2/2+(k-G)*s < ν*r^2/2+(k-G)*r := by
  nlinarith [mul_pos hn (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
    congrArg (fun x : ℝ => x*(s-r)) h]
theorem solution_adjoint (p q r H F a b c d e m x y z U V : ℝ) :
    p*(-q*m+a*x-b*z+H*U)+r*(c*x+d*z-V)+y*(F*x-m-e*z) =
      (-p*q-y)*m+(p*a+r*c+y*F)*x+(r*d-p*b-y*e)*z+p*H*U-r*V := by ring
theorem solution_distinct_norms :
    (4:ℝ)^2 ≤ 4^2 ∧ (3:ℝ)^2 ≤ 4^2 ∧ (4:ℝ)^2+3^2 > 4^2 := by norm_num

open scoped RealInnerProductSpace
theorem solution_no_active {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g u : E) (ν k : ℝ) (hn : 0 < ν) (hg : ‖g‖ ≤ k)
    (hvi : ⟪g, u⟫ + ν*‖u‖^2 + k*‖u‖ ≤ 0) : u = 0 := by
  by_contra ne
  have a := real_inner_le_norm (-g) u
  rw [inner_neg_left,norm_neg] at a
  linarith [mul_le_mul_of_nonneg_right hg (norm_nonneg u),
    mul_pos hn (sq_pos_of_pos (norm_pos_iff.mpr ne))]

theorem solution_multiple_subgradients :
    (∀ x : ℝ, 0*x ≤ |x|) ∧ (∀ x : ℝ, 1*x ≤ |x|) ∧ (0:ℝ) ≠ 1 := by
  exact ⟨fun x => by simp,
    fun x => by simpa using le_abs_self x, by norm_num⟩

theorem solution_unique_multiplier (g k a b : ℝ) (hk : 0 < k)
    (ha : g+k*a = 0) (hb : g+k*b = 0) : a = b := by
  exact mul_left_cancel₀ hk.ne' (by linarith : k*a=k*b)

theorem solution_endpoint (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ 5*x+x^2+|x| ∧ ¬ (|(5:ℝ)| ≤ 1) := by
  exact ⟨by positivity,by norm_num⟩

end
end BioProblems.Proofs.SparseTreatment
