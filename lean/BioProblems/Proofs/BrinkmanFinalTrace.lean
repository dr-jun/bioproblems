import BioProblems.Statements.BrinkmanFinalTrace
open BioProblems.Statements.BrinkmanFinalTrace

/- CHB1–8, A1–A4, OCP and §5, adjoint terminal condition, ASS:UNIQ, UNIQ1–2.
   https://arxiv.org/src/1903.00333 -/
namespace BioProblems.Proofs.BrinkmanFinalTrace
noncomputable section

theorem solution_backwards (x y : ℝ) : x^2 = y^2 - (y-x)*(y+x) := by ring
theorem solution_terminal_obstruction (a T u v : ℝ) (ha : 0 < a) (ht : 0 < T)
    (h : u ≠ v) : 0 < (terminal a u v T)^2 := by
  apply sq_pos_of_ne_zero
  rw [show terminal a u v T = a*(v-u)*T by unfold terminal; ring]
  exact mul_ne_zero (mul_ne_zero ha.ne' (sub_ne_zero.mpr (Ne.symm h))) ht.ne'
theorem solution_projection_error :
    |(1:ℝ)/2/(1/4)-0| > 1*(1/2) := by norm_num
theorem solution_product_bound (h g p q k : ℝ) (hk : 0 < k) (hh : |h| ≤ 1) :
    |h*p/k-g*q/k| ≤ (|p-q|+|q| * |h-g|)/k := by
  rw [← sub_div, abs_div, abs_of_pos hk, show h*p-g*q = h*(p-q)+q*(h-g) by ring]
  apply div_le_div_of_nonneg_right _ hk.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul_of_nonneg_right hh (abs_nonneg (p-q))]
theorem solution_corrected_contraction (d A B C k : ℝ) (hd : 0 ≤ d)
    (h : k*d ≤ (A+B+C)*d) (hl : A+B+C < k) : d = 0 := by
  by_contra ne
  exact (not_lt.mpr h) (mul_lt_mul_of_pos_right hl (hd.lt_of_ne (Ne.symm ne)))
theorem solution_constant_cost (a b k u v z T : ℝ) :
    a/2*((-u*T-z)^2-(-v*T-z)^2) + (b*T^3/6+k*T/2)*(u^2-v^2) =
    (a*T*(v*T+z)+(b*T^3/3+k*T)*v)*(u-v) +
    (a*T^2/2+b*T^3/6+k*T/2)*(u-v)^2 := by ring

end
end BioProblems.Proofs.BrinkmanFinalTrace
