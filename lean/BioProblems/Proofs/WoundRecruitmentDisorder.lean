import BioProblems.Statements.WoundRecruitmentDisorder
open BioProblems.Statements.WoundRecruitmentDisorder

namespace BioProblems.Proofs.WoundRecruitmentDisorder

/- arXiv:2612.04339 · 1D 3-Spring Model, Recruitment threshold to first-neighbor cells, Disorder, Figs. 2–4 · https://arxiv.org/abs/2612.04339 -/
theorem solution_minimum (g x u v : ℝ) (e : (3+2*g)*v=g*x) :
    (u^2+u^2+4*u^2+g*(x-2*u)^2)-(v^2+v^2+4*v^2+g*(x-2*v)^2) =
    (6+4*g)*(u-v)^2 := by linear_combination 4*(u-v)*e
theorem solution_relax (g x d : ℝ) (h : 0 ≤ g) :
    d ≤ shift g x ↔ d*(3+2*g) ≤ g*x := by
  unfold shift
  rw [le_div_iff₀ (by positivity)]
theorem solution_homogeneous (g d : ℝ) (h : 0 ≤ g) (hd : d < 1/2) :
    d ≤ shift g 1 ↔ 3*d/(1-2*d) ≤ g := by
  rw [solution_relax _ _ _ h,div_le_iff₀ (by linarith : 0 < 1-2*d)]
  constructor <;> intro e <;> linarith
theorem solution_ceiling (g : ℝ) (h : 0 ≤ g) : shift g 1 < 1/2 := by
  unfold shift
  rw [div_lt_iff₀ (by positivity)]
  linarith
theorem solution_disordered (g d u v : ℝ) (h : 0 < g) :
    d*(1-u) ≤ shift g (1+u+v) ↔ d*(3+2*g)/g ≤ 1+u+v+d*(3+2*g)/g*u := by
  rw [solution_relax _ _ _ h.le, div_le_iff₀ h]
  field_simp
  constructor <;> intro e <;> nlinarith
theorem solution_bounds (d C u v : ℝ) (hc : 0 ≤ C)
    (a : -d ≤ u) (b : u ≤ d) (c : -d ≤ v) (e : v ≤ d) :
    1-C-(2+C)*d ≤ 1-C+(1+C)*u+v ∧ 1-C+(1+C)*u+v ≤ 1-C+(2+C)*d := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a hc,mul_le_mul_of_nonneg_left b hc]
theorem solution_mf (g p n d : ℝ) (h : 0 < n+1) :
    d ≤ g*p^2/(2*(n+1)) ↔ 2*(n+1)*d ≤ g*p^2 := by
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm d]

end BioProblems.Proofs.WoundRecruitmentDisorder
