import BioProblems.Statements.SalicylateJointEvidence
open BioProblems.Statements.SalicylateJointEvidence

namespace BioProblems.Proofs.SalicylateJointEvidence

/- PMC4905731 · Eqs. 6–14, 19–21, Fig. 2 and Tables 2, 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4905731/ -/
theorem solution_balance (a b c d S P E C G : ℝ) :
    (-a*S*E+b*C)+(a*S*E-(b+c)*C)+(-d*P*E+c*C-G*P) = -G*P-d*P*E ∧
    (-a*S*E+b*C)+(a*S*E+d*P*E-(b+c)*C)+(-d*P*E+c*C-G*P) = -G*P := by
  constructor <;> ring
theorem solution_sink : -(0:ℝ)-1*1*1 ≠ -0 := by norm_num
theorem solution_equilibrium (a b c d S P E C : ℝ) (he : E≠0)
    (h : a*S*E=b*C) (k : d*P*E=c*C) : a*c*S=b*d*P := by
  apply mul_right_cancel₀ he
  linear_combination c*h-b*k
theorem solution_ratio_counter : ((2:ℝ)^2*1/(1*1^2)) ≠ 2*1/(1*1) := by norm_num
theorem solution_two (v w k l x y : ℝ) (hv : 0<v) (hk : 0<k) (hl : 0<l)
    (hx : 0<x) (hy : 0<y) (hn : x≠y)
    (h : rate v k x=rate w l x) (g : rate v k y=rate w l y) :
    v=w ∧ k=l := by
  unfold rate at h g
  rw [div_eq_div_iff (by positivity) (by positivity)] at h g
  have hp : (v-w)*(x-y)=0 := by
    apply mul_right_cancel₀ (mul_ne_zero hx.ne' hy.ne')
    linear_combination y*h-x*g
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hn))
  subst w
  exact ⟨rfl,by linarith [mul_left_cancel₀ (mul_ne_zero hv.ne' hx.ne') h]⟩
theorem solution_gram (a b c d : ℝ) :
    (a^2+c^2)*(b^2+d^2)-(a*b+c*d)^2=(a*d-b*c)^2 := by ring
theorem solution_contrast (a b c d u v : ℝ) :
    (a*u+b*v)^2 ≤ (a*u+b*v)^2+(c*u+d*v)^2 ∧
    ((a*u+b*v)^2=(a*u+b*v)^2+(c*u+d*v)^2 ↔ c*u+d*v=0) := by
  constructor
  · linarith [sq_nonneg (c*u+d*v)]
  · rw [eq_comm,add_eq_left,sq_eq_zero_iff]

end BioProblems.Proofs.SalicylateJointEvidence
