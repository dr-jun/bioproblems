import BioProblems.Statements.CancerBranchingExtinction
open BioProblems.Statements.CancerBranchingExtinction

namespace BioProblems.Proofs.CancerBranchingExtinction

/- PMC2766072 · Stochastic process, Eqs. 1–19 and Figs. 6–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2766072/ -/
theorem solution_probability (b d u e z : ℝ) :
    first b d u e z = (1-z)*(d-b*(1-u)*z)-b*u*(1-e)*z := by
  unfold first
  ring

theorem solution_unique {b d u e x y : ℝ} (hb : 0 < b) (hu : 0 < u) (hU : u ≤ 1)
    (he : e < 1) (hX : x < 1) (hY : y < 1)
    (hx : first b d u e x = 0) (hy : first b d u e y = 0) : x = y := by
  have p : 0 < b*(1-u)*(1-x)*(1-y) + b*u*(1-e) := by
    have a := sub_pos.mpr hX
    have c := sub_pos.mpr hY
    have f := sub_pos.mpr he
    have g := sub_nonneg.mpr hU
    positivity
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (show (x-y)*(b*(1-u)*(1-x)*(1-y)+b*u*(1-e)) = 0 from ?_)).resolve_right p.ne'
  unfold first at hx hy
  linear_combination (1-x)*hy + (y-1)*hx

theorem solution_cycle {m a b g : ℝ} (hg : g < 1) :
    m = a + b + g*m ↔ m = (a+b)/(1-g) := by
  rw [eq_div_iff (sub_pos.mpr hg).ne']
  constructor <;> intro h <;> linarith

theorem solution_compare {a b g h : ℝ} (hg : g < 1) (hh : h < 1) :
    a/(1-g) < b/(1-h) ↔ a*(1-h) < b*(1-g) :=
  div_lt_div_iff₀ (sub_pos.mpr hg) (sub_pos.mpr hh)

theorem solution_order (a b g h : ℝ) :
    a+g*b < b+h*a ↔ a*(1-h) < b*(1-g) := by
  constructor <;> intro h₀ <;> linarith

theorem solution_conditional {p q y z : ℝ} (hp : 0 < p) (hq : 0 < q) :
    y/p < z/q ↔ y*q < z*p := div_lt_div_iff₀ hp hq

theorem solution_period {a b c d q : ℝ} (h : 0 < c*q+d) :
    (a*q+b)/(c*q+d) = q ↔ c*q^2+(d-a)*q-b = 0 := by
  rw [div_eq_iff h.ne']
  constructor <;> intro hq <;> linarith

theorem solution_survival {b d q : ℝ} (hb : 0 < b) (hq : q < 1)
    (h : d+b*q^2=(b+d)*q) : q = d/b := by
  rw [eq_div_iff hb.ne']
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (q*b-d)*(1-q)=0 by nlinarith)).resolve_right
  exact (sub_pos.mpr hq).ne'

theorem solution_subcritical {b d q : ℝ} (hb : 0 < b) (hd : b ≤ d) (hq : q ≤ 1)
    (h : d+b*q^2=(b+d)*q) : q = 1 := by
  by_contra hn
  have hl := lt_of_le_of_ne hq hn
  have := solution_survival hb hl h
  have he := (eq_div_iff hb.ne').mp this
  nlinarith

theorem solution_critical_zero_birth {d q : ℝ} (hd : 0 < d)
    (h : d = d*q) : q = 1 := by
  apply mul_left_cancel₀ hd.ne'
  rw [mul_one]; exact h.symm

theorem solution_preexisting_counter :
    (1-(1/2:ℝ)^1 ≠ 1) ∧ ((1:ℝ) ≠ ((1:ℝ)/2)^1) ∧
    (1-(1-0:ℝ)*1 ≠ 1-(1-0:ℝ)*(1/2)) := by norm_num

theorem solution_preexisting {b d q : ℝ} (j : ℕ) (hb : 0 < b) (hq : q < 1)
    (h : d+b*q^2=(b+d)*q) (p : ℝ) :
    1-(1-p)*q^j = 1-(1-p)*(d/b)^j := by rw [solution_survival hb hq h]

end BioProblems.Proofs.CancerBranchingExtinction
