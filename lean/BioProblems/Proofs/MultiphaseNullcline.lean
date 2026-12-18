import BioProblems.Statements.MultiphaseNullcline

open BioProblems.Statements.MultiphaseNullcline

/- Eqs. (1.3)–(1.6), Theorem 3.1, Condition and Lemma 4.1, Eq. (4.2)
   https://arxiv.org/src/1801.05389 -/
namespace BioProblems.Proofs.MultiphaseNullcline
noncomputable section

theorem solution_residual : immune (1/2) (1/2)=1/12 ∧ immune (1/2) (1/2) ≠ 0 := by
  norm_num [immune]
theorem solution_repair (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) :
    immune x z=0 ↔ x^2-3*x+1=0 := by
  have e : immune x z*(x+1)= -(x^2-3*x+1)*z := by unfold immune;field_simp;ring
  constructor
  · intro h
    rw [h,zero_mul] at e
    exact neg_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hz.ne')
  · intro h
    rw [h,neg_zero,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (by linarith)
theorem solution_decay (x k a r : ℝ) (hx : 0 ≤ x) (hk : 0 < k)
    (ha : 0 < a) (h : r < k*a) : r*x/(x+k) ≤ a*x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h.le hx,mul_nonneg ha.le (sq_nonneg x)]

end
end BioProblems.Proofs.MultiphaseNullcline
