import BioProblems.Statements.RecurrenceCurvature
open BioProblems.Statements.RecurrenceCurvature

namespace BioProblems.Proofs.RecurrenceCurvature

/- arXiv:2502.17455v1 · Assumptions 1–2, our_system, partial_derivatives_4, steady_recurrence_existence_3 and paragraph after F_H_0 · https://arxiv.org/abs/2502.17455v1 -/
theorem solution_transfer (t s u k l : ℝ) :
    HasDerivAt (fun z => lossStem z s u k l) (-(u*s*(l-2*t)/(k*l))) t := by
  have h := ((((hasDerivAt_id' t).const_mul (u*s)).mul
    ((hasDerivAt_id' t).const_sub l)).div_const (k*l)).neg
  rw [show -(u*s*(l-2*t)/(k*l)) = -((u*s*1*(l-t)+u*s*t*(-1))/(k*l)) by ring]
  exact h
theorem solution_sign :
    -(1*1*((4:ℝ)-2*1)/(2*4)) = -(1/4) ∧
    (1*1*((4:ℝ)-2*1)/(2*4)) ≠ -(1/4) := by norm_num
theorem solution_curvature (s h r k b g m : ℝ) :
    supply (s+h) r k b g m - 2*supply s r k b g m + supply (s-h) r k b g m =
      2*h^2*r*(b*(k-1)-g-m-3*b*s) := by unfold supply; ring
theorem solution_nonconcave :
    2*supply 1 1 100 1 1 1 < supply (3/2) 1 100 1 1 1 + supply (1/2) 1 100 1 1 1 := by
  norm_num [supply]
theorem solution_log_ratio (a b g m s : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hm : 0 < m) (hs : 0 ≤ s) :
    b/(g+m+b*s)-a*b/(a*(g+b*s)+m) = b*m*(1-a)/((g+m+b*s)*(a*(g+b*s)+m)) := by
  field_simp; ring
theorem solution_decay (t s d f e : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hd : d ≤ f) (hd' : d ≤ e) :
    -(f*t)-e*s ≤ -d*(t+s) := by
  nlinarith [mul_le_mul_of_nonneg_right hd ht, mul_le_mul_of_nonneg_right hd' hs]
theorem solution_zero_case (r k s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : r*(k-s)*s = 0) : s = k := by
  have ha := (mul_eq_zero.mp h).resolve_right hs.ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hr.ne')).symm
theorem solution_capacity_witness :
    (1:ℝ)*(10-10)*10 = 0 ∧ (10:ℝ) ≠ 0 := by norm_num
theorem solution_coexistence (t s z a b c d : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hz : 0 < z)
    (h : (a-b)*t+z = 0) (h' : (c-d)*s-z = 0) : a < b ∧ d < c := by
  constructor <;> by_contra! hc <;> nlinarith
theorem solution_cutoff (r a g m u : ℝ) (ha : 0 < a)
    (hg : 0 < g) (hm : 0 < m) :
    r-((a*g+m)/(g+m))*u < 0 ↔ r*(g+m)/(a*g+m) < u := by
  rw [sub_neg,div_lt_iff₀ (by positivity),div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith
theorem solution_distinct_bounds :
    (1:ℝ)*(1+1)/((1/2)*1+1) < 2 ∧ ¬ (1:ℝ)*(1+1)/((1/2)*1) < 2 ∧
    (1:ℝ)/((1/2)*1+1) ≠ 1/((1/4)*1+1) := by norm_num

end BioProblems.Proofs.RecurrenceCurvature
