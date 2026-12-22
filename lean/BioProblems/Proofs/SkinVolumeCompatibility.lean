import BioProblems.Statements.SkinVolumeCompatibility
open BioProblems.Statements.SkinVolumeCompatibility

namespace BioProblems.Proofs.SkinVolumeCompatibility

/- PMC11336155 · Macro-scale and mechanical data analysis, Micro-scale data analysis, Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11336155/ -/
theorem solution_finite {x y : ℝ} (hx : 1 < x) (h : x*y^2=1) :
    -green y / green x = 1/(x*(x+1)) ∧ 1/(x*(x+1)) < 1/2 := by
  have hp : 0 < x := by linarith
  have hd : 0 < green x := by unfold green; nlinarith
  rw [div_eq_div_iff hd.ne' (by positivity : x*(x+1) ≠ 0),
    div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
  unfold green
  constructor
  · linear_combination -(x+1)*h/2
  · nlinarith

theorem solution_jacobian (x y z shear : ℝ) :
    ((x^2)*(y^2+shear^2)-(x*shear)^2)*z^2=(x*y*z)^2 := by ring

theorem solution_missing_thickness {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*y*a=x*y*b ↔ a=b := mul_right_inj' (by positivity : x*y ≠ 0)

theorem solution_distinct :
    green 2=3/2 ∧ green 1=0 ∧ (2:ℝ)*1*(1/2)=1 ∧ (2:ℝ)*1*1=2 := by norm_num [green]

theorem solution_secant {x y : ℝ} (h : x < y) (a b : ℝ) :
    ((a*y+b*y^2)-(a*x+b*x^2))/(y-x)=a+b*(y+x) := by
  rw [div_eq_iff (sub_pos.mpr h).ne']
  ring

theorem solution_ratio {x y u v : ℝ} (hx : 0 < x) (hy : x < y) :
    -v/y = -(v-u)/(y-x) ↔ v*x=u*y := by
  rw [div_eq_div_iff (by linarith : y ≠ 0) (sub_pos.mpr hy).ne']
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.SkinVolumeCompatibility
