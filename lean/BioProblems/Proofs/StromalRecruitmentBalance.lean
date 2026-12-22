import BioProblems.Statements.StromalRecruitmentBalance

noncomputable section
namespace BioProblems.Proofs.StromalRecruitmentBalance
open BioProblems.Statements.StromalRecruitmentBalance

theorem solution_delayed (g x h a b c k : ℝ) :
    (g-h)*x+(h*x-k*a)+k*(a-b)+k*(b-c)=g*x-k*c := by ring
theorem solution_recruitment (g x y d m h : ℝ) (hd : 0<d) (hy : 0<y) :
    d*((g*y/d-h*x)*y-x*(g-m)*y)/y^2=g-(g+h-m)*(d*x/y) := by
  field_simp
  ring
theorem solution_crossover (g h m z : ℝ)
    (hd : 0 < g+h-m) :
    g-(g+h-m)*z < 0 ↔ g/(g+h-m) < z := by
  rw [div_lt_iff₀ hd]
  constructor <;> intro hh <;> nlinarith
theorem solution_boundary (g z : ℝ) (hg : 0≤g) (h : z ≤ 1) :
    0 ≤ g*(1-z) := mul_nonneg hg (sub_nonneg.mpr h)
theorem solution_endpoint (r i v k : ℝ) (hv : 0<v) (hk : 0<k) :
    k*((r-v)/v) < k*((i-v)/v) ↔ r < i := by
  rw [mul_lt_mul_iff_right₀ hk,div_lt_div_iff_of_pos_right hv]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.StromalRecruitmentBalance
