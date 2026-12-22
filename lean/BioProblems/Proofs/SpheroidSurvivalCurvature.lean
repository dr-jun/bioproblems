import BioProblems.Statements.SpheroidSurvivalCurvature

noncomputable section
namespace BioProblems.Proofs.SpheroidSurvivalCurvature
open BioProblems.Statements.SpheroidSurvivalCurvature

theorem solution_derivative (p q x t : ℝ) :
    HasDerivAt (survival p q x)
      (-x*(p+(p+q)*q*x*t)*Real.exp (-(p+q)*x*t)) t := by
  have hf := ((hasDerivAt_id' t).const_mul (q*x)).const_add 1
  have hg := ((hasDerivAt_id' t).const_mul (-(p+q)*x)).exp
  convert hf.mul hg using 1 <;> first | rfl | ring
theorem solution_mixture (a b u v c d : ℝ) :
    (a+b)*(a*(u^2-c)+b*(v^2-d))-(a*u+b*v)^2 =
    a*b*(u-v)^2-(a+b)*(a*c+b*d) := by ring
theorem solution_logsign (s a b : ℝ) (hs : 0<s) :
    0 < b/s-(a/s)^2 ↔ a^2 < s*b := by
  field_simp
  constructor <;> intro h <;> linarith
theorem solution_concavity (q x t : ℝ) (hq : 0<q) (hx : 0<x) (ht : 0≤t) :
    -(q*x/(1+q*x*t))^2 < 0 := neg_neg_of_pos (by positivity)
theorem solution_variance_threshold (w u v c d : ℝ) :
    0 < w*(u^2-c)+(1-w)*(v^2-d)-(w*u+(1-w)*v)^2 ↔
    w*c+(1-w)*d < w*(1-w)*(u-v)^2 := by
  constructor <;> intro h <;> linarith
theorem solution_oxygen_counter :
    printed 3 1 0 = 1 ∧ printed 3 1 1 = 2 ∧ corrected 3 1 0 = 3 := by
  norm_num [printed, corrected]
theorem solution_oxygen_order (M H P Q : ℝ) (hm : 1<M) (hh : 0<H)
    (hp : 0≤P) (hq : P<Q) :
    printed M H P < printed M H Q ∧ corrected M H Q < corrected M H P := by
  have hq0 : 0<Q := by linarith
  have h : 0 < H*(M-1)*(Q-P) := mul_pos (mul_pos hh (sub_pos.mpr hm)) (sub_pos.mpr hq)
  unfold printed corrected
  constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;> linarith
theorem solution_core_cubic (a b : ℝ) :
    core a - core b = (b-a)*(3*(a+b)-2*(a^2+a*b+b^2)) := by
  unfold core
  ring
theorem solution_core_unique (a b : ℝ) (ha : 0≤a) (hb : b≤1) (h : a<b) :
    core b < core a := by
  have h1 : 0<b := by linarith
  have h2 : 0<1-a := by linarith
  have hp : 0 < b*(1-a) := mul_pos h1 h2
  have h3 : 0 < 3*(a+b)-2*(a^2+a*b+b^2) := by
    nlinarith [mul_nonneg ha h2.le, mul_nonneg h1.le (sub_nonneg.mpr hb),
      mul_nonneg ha (sub_nonneg.mpr hb)]
  exact sub_pos.mp ((solution_core_cubic a b).symm ▸
    (show 0 < (b-a)*(3*(a+b)-2*(a^2+a*b+b^2)) from mul_pos (sub_pos.mpr h) h3))
theorem solution_multiple_roots : core ((1-Real.sqrt 3)/2) = 1/2 ∧
    core (1/2) = 1/2 ∧ core ((1+Real.sqrt 3)/2) = 1/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold core
  refine ⟨?_, by norm_num, ?_⟩
  · linear_combination (-Real.sqrt 3 / 4)*h
  · linear_combination (Real.sqrt 3 / 4)*h
theorem solution_shell_bias (r d : ℝ) :
    ((r+d)^3-r^3)/3 - d*(r+d/2)^2 = d^3/12 := by ring
theorem solution_shell_counter : 3*((1:ℝ)/2)^2 ≠ 1 := by norm_num
theorem solution_partition (n a R : ℝ) (h : R^3 ≠ n^3) :
    (a^3-n^3)/(R^3-n^3)+(R^3-a^3)/(R^3-n^3) = 1 := by
  rw [← add_div, div_eq_iff (sub_ne_zero.mpr h)]
  ring
theorem solution_step_counter :
    (1:ℝ)/printed 3 1 0 > 1/printed 3 1 1 := by norm_num [printed]
theorem solution_pure_heterogeneous (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : u ≠ v) :
    0 < (a+b)*(a*u^2+b*v^2)-(a*u+b*v)^2 := by
  have hh := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  linarith
theorem solution_initial_widr (m v : ℝ) (hm : 0 < m) (hv : v ≤ m) :
    (1/25:ℝ)^2*v-(7/10:ℝ)^2*m < 0 := by linarith

end BioProblems.Proofs.SpheroidSurvivalCurvature
