import BioProblems.Statements.OxygenScheduleOrder

noncomputable section
namespace BioProblems.Proofs.OxygenScheduleOrder
open BioProblems.Statements.OxygenScheduleOrder

theorem solution_best (x y u : ℝ) (hs : 0<x+y) :
    fit x y u=x^2/(x+y)-(x+y)*(u-y/(x+y))^2 := by
  unfold fit
  field_simp
  ring

theorem solution_maximum (x y u : ℝ) (hs : 0<x+y) :
    fit x y u ≤ x^2/(x+y) ∧ (fit x y u=x^2/(x+y) ↔ u=y/(x+y)) := by
  rw [solution_best _ _ _ hs]
  refine ⟨sub_le_self _ (mul_nonneg hs.le (sq_nonneg _)),?_⟩
  rw [sub_eq_self,mul_eq_zero,or_iff_right hs.ne',sq_eq_zero_iff,sub_eq_zero]

theorem solution_budget (n B d : ℝ) (hd : 0<d) : (n*d≤B ∧ B<(n+1)*d) ↔
    n≤B/d ∧ B/d<n+1 := by rw [le_div_iff₀ hd,div_lt_iff₀ hd]

theorem solution_lq (a b x y h : ℝ) (hx : 0<x) (hy : x<y) (hh : 0<h) :
    dose a b x h < dose a b y h ↔ a<b*h := by
  have hy' := hx.trans hy
  unfold dose
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  field_simp
  constructor
  · intro e; by_contra! g; nlinarith [mul_nonneg (sub_nonneg.mpr (show x≤y by linarith))
      (sub_nonneg.mpr g)]
  · intro e; nlinarith [mul_pos (sub_pos.mpr hy) (sub_pos.mpr e)]

theorem solution_oxygen (a b h o : ℝ) (ho : 0<o) :
    (a/o<b/o^2*h) ↔ a*o<b*h := by field_simp

theorem solution_flip :
    dose 1 1 1 (3/2)<dose 1 1 2 (3/2) ∧
    dose (1/2) (1/4) 2 (3/2)<dose (1/2) (1/4) 1 (3/2) := by norm_num [dose]

theorem solution_front (x t m : ℝ) (h : 0≤t) (hx : t ≤ m) (e : x=m) :
    4*m/5≤x := by linarith


theorem solution_same_budget : 20*(1:ℝ)*(1+1/2)=30 ∧ 4*(3:ℝ)*(1+3/2)=30 ∧
    (1:ℝ)+2/(3*(1/2)+1)=9/5 ∧ (1:ℝ)+2/(3*1+1)=3/2 := by norm_num

theorem solution_uniform :
    Real.exp (-(1/10)*(20*(1/(9/5)+(1/(9/5))^2))) >
    Real.exp (-(1/10)*(4*(3/(9/5)+(3/(9/5))^2))) := by
  rw [gt_iff_lt,Real.exp_lt_exp]
  norm_num

theorem solution_heterogeneous :
    Real.exp (-8/9)+Real.exp (-20/9) < Real.exp (-4/5)+Real.exp (-12/5) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4/45)) (Real.exp_pos (-8/9)).le
  have g := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-8/45)) (Real.exp_pos (-20/9)).le
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4/3)) (Real.exp_pos (-20/9)).le
  rw [← Real.exp_add,show (-8/9:ℝ)+4/45= -4/5 by ring] at h
  rw [← Real.exp_add,show (-20/9:ℝ)+ -8/45= -12/5 by ring] at g
  rw [← Real.exp_add,show (-20/9:ℝ)+4/3= -8/9 by ring] at e
  linarith [Real.exp_pos (-20/9)]

theorem solution_heterogeneous_exponents :
    -(1/10:ℝ)*(20*(1/3+(1/3)^2))= -8/9 ∧
    -(1/10:ℝ)*(4*(3/3+(3/3)^2))= -4/5 ∧
    -(1/10:ℝ)*(20*(1/(3/2)+(1/(3/2))^2))= -20/9 ∧
    -(1/10:ℝ)*(4*(3/(3/2)+(3/(3/2))^2))= -12/5 := by norm_num

end BioProblems.Proofs.OxygenScheduleOrder
