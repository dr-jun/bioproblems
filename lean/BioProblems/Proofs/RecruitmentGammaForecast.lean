import BioProblems.Statements.RecruitmentGammaForecast

namespace BioProblems.Proofs.RecruitmentGammaForecast

/- 2411.17393 · §§2–4, Lemmas 1–2, E,S²,A,B and Poisson test · https://arxiv.org/abs/2411.17393 -/
open BioProblems.Statements.RecruitmentGammaForecast

theorem solution_gap (u v x y : ℝ) : gap u v x y=u*v*x*y*(x-y)^2 := by
  unfold gap
  ring

theorem solution_equality (u v x y : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) : gap u v x y=0 ↔ x=y := by
  rw [solution_gap]
  simp [hu.ne',hv.ne',hx.ne',hy.ne',sub_eq_zero]

theorem solution_variance (m x r : ℝ) :
    m*x*(x-r)^2=m*x^3-2*r*(m*x^2)+r^2*(m*x) := by ring

theorem solution_moments (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    m^2/d*(d/m)=m ∧ m^2/d*(d/m)^2=d := by
  constructor <;> field_simp

theorem solution_condition (a b x y : ℝ) (hp : 0 < a+b) (hq : 0 < x+y) :
    a/(a+b)=x/(x+y) ↔ a*y=b*x := by
  rw [div_eq_div_iff hp.ne' hq.ne']
  constructor <;> intro h <;> linarith

theorem solution_contrast_variance (u v a b : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (a*u+b*v)*u*v/(u+v)^2 + a*u*(v/(u+v))^2 + b*v*(u/(u+v))^2 =
    u*v*(a+b)/(u+v) := by
  field_simp
  ring

theorem solution_no_direction :
    ¬ upper ((1:ℝ)/4+1/2) (1/10) ∧ ¬ upper ((1:ℝ)/2+1/4) (1/10) ∧
    0 < (2:ℝ)*(2/3)*(1/3) := by norm_num [upper]

theorem solution_two_tails (p q mass α : ℝ) (h : p+q=1+mass) (hm : 0 ≤ mass)
    (ha : α < 1/2) (hu : upper p α) : ¬ upper q α := by
  unfold upper at *
  linarith

end BioProblems.Proofs.RecruitmentGammaForecast
