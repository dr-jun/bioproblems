import BioProblems.Statements.PanCancerEnvelope
open BioProblems.Statements.PanCancerEnvelope

/- Combination treatment optimization, Eqs. (1)–(8).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8747684.1/PMC8747684.1.xml -/
namespace BioProblems.Proofs.PanCancerEnvelope
noncomputable section

theorem solution_permute {I : Type} [Fintype I] (w c : I → ℝ)
    (σ : Equiv.Perm I) :
    (∏ i, w (σ i)) = ∏ i, w i ∧ (∑ i, c (σ i)) = ∑ i, c i :=
  ⟨Equiv.prod_comp σ w,Equiv.sum_comp σ c⟩

theorem solution_two_rounds (a b r : ℝ) (ha : 0 ≤ a) (hb : a < b) :
    worst a b b a + r < worst a b a b + r ∧
    worst a b b a + r < worst b a b a + r := by
  have h : a*b < b*b := by nlinarith
  unfold worst
  rw [mul_comm b a, max_self]
  exact ⟨add_lt_add_left (lt_max_of_lt_right h) _,
    add_lt_add_left (lt_max_of_lt_left h) _⟩

theorem solution_increment (x y : ℝ) :
    (x*y=y ↔ x=1 ∨ y=0) ∧ (1/2:ℝ)*(1/2)≠1/2 ∧ x*y-y=(x-1)*y := by
  have h : x*y=y ↔ (x-1)*y=0 := by constructor <;> intro h <;> linarith
  rw [h,mul_eq_zero,sub_eq_zero]
  exact ⟨Iff.rfl,by norm_num,by ring⟩

theorem solution_bound (p q x y B E D H : ℝ)
    (hp : |p-q| ≤ E) (hx : |x| ≤ B) (hq : |q| ≤ H) (hy : |x-y| ≤ D) :
    |p*x-q*y| ≤ E*B+H*D := by
  rw [show p*x-q*y = (p-q)*x+q*(x-y) by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hp hx (abs_nonneg _) (le_trans (abs_nonneg _) hp))
    (mul_le_mul hq hy (abs_nonneg _) (le_trans (abs_nonneg _) hq))

end
end BioProblems.Proofs.PanCancerEnvelope
