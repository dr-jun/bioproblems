import BioProblems.Statements.TumourApproachLaw
open BioProblems.Statements.TumourApproachLaw

namespace BioProblems.Proofs.TumourApproachLaw

/- arXiv:1907.10284, force and sign models, apprProb and both triplet log likelihoods · https://arxiv.org/abs/1907.10284 -/
theorem solution_two_distances (s t r R d e : ℝ) (hr : r < R) (hs : s ≠ 0)
    (hd : 0 < d) (he : 0 < e) (a : effect s r d = effect t r e)
    (b : effect s R d = effect t R e) : s = t ∧ d = e := by
  unfold effect at a b
  have u : Real.exp (-r/d)*Real.exp (-R/e) = Real.exp (-R/d)*Real.exp (-r/e) := by
    apply mul_left_cancel₀ hs
    rw [← mul_assoc, a, ← mul_assoc s, b]
    ring
  rw [← Real.exp_add, ← Real.exp_add] at u
  replace u := Real.exp_injective u
  field_simp at u
  have h : (R-r)*(d-e) = 0 := by linarith
  have v := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_pos.mpr hr).ne')
  subst e
  exact ⟨mul_right_cancel₀ (Real.exp_pos _).ne' a,rfl⟩

theorem solution_area_density (r w z : ℝ) (hr : 0 < r) :
    ((r/w^2)*z)/r = z/w^2 := by
  rw [div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ hr.ne']

theorem solution_score_reversal :
    1 < Real.exp (3/8) ∧ Real.exp (3/8) < 2 := by
  refine ⟨Real.one_lt_exp_iff.mpr (by norm_num), ?_⟩
  have h := Real.add_one_le_exp (-(3/8))
  rw [Real.exp_neg] at h
  have h' := (le_inv_comm₀ (by norm_num : (0:ℝ) < -(3/8)+1) (Real.exp_pos _)).mp h
  norm_num at h'
  linarith

end BioProblems.Proofs.TumourApproachLaw
