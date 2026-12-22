import BioProblems.Statements.MultiarmSelectionLaw
open BioProblems.Statements.MultiarmSelectionLaw

namespace BioProblems.Proofs.MultiarmSelectionLaw

/- PMC5792025 · Eqs. (1)–(12), Table 1 and adjusted sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC5792025/ -/
theorem solution_scale (u v d e : ℝ) (hv : 0 < v) (hd : 0 < d) (he : 0 < e) :
    ratio u v d e = e/d*(u/v) := by
  unfold ratio
  field_simp
theorem solution_table : ((0:ℝ)^2+(-1)^2+(-2)^2)/2-(-3)^2/6=1 ∧
    (3:ℝ)-((0:ℝ)^2+(-1)^2+(-2)^2)/2=1/2 ∧ ratio 1 (1/2) 2 3≠(1:ℝ)/(1/2) := by
  norm_num [ratio]
theorem solution_partition (n N g h c : ℝ) : (g/n-c^2/N)+(h-g/n) = h-c^2/N := by ring
theorem solution_lambda (a x σ : ℝ) (hs : 0 < σ) :
    (a/σ)^2*x=a^2*x/σ^2 := by field_simp
theorem solution_sigma_counter : (((1:ℝ)/2)^2)*1 ≠ 1^2*1 ∧
    (((1:ℝ)/2)^2)*(1/2)=1/8 := by norm_num
theorem solution_tail (x c : ℝ) (hx : 0 ≤ x) : c ≤ |x| ↔ ¬x < c := by
  rw [abs_of_nonneg hx,not_lt]
theorem solution_change (p q d : ℝ) (hp : 0 < p) : p*q>d*p ↔ q>d := by
  rw [mul_comm d p]
  exact mul_lt_mul_iff_right₀ hp
theorem solution_projections {R : Type*} [Ring R] (P J : R)
    (hp : P*P=P) (hj : J*J=J) (h : P*J=J) (h' : J*P=J) :
    (P-J)*(P-J)=P-J ∧ (1-P)*(1-P)=1-P ∧ (P-J)*(1-P)=0 := by
  simp only [sub_mul,mul_sub,hp,hj,h,h',one_mul,mul_one,sub_self,sub_zero,and_self]

end BioProblems.Proofs.MultiarmSelectionLaw
