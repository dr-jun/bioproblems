import BioProblems.Statements.ProgenitorReproducibility
open BioProblems.Statements.ProgenitorReproducibility

namespace BioProblems.Proofs.ProgenitorReproducibility

/- arXiv:2503.19375 · Methods, Cellular Potts Model, Gene regulatory network and morphogens, Reproducibility score · https://arxiv.org/abs/2503.19375 -/
theorem solution_reverse : (0:ℝ)+0.05*(0-1)<0 := by norm_num
theorem solution_length : (8:ℝ)/10^7 / (2/1000) / (1/250)^2 = 5^2 ∧
    (8:ℝ)/10^7 / (2/1000)*(1/250) ≠ 5^2 := by norm_num
theorem solution_range (x y f : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (g : x ≤ 1.2) (h : y ≤ 1.2) (i : f ≤ 1) :
    0 ≤ step x y f ∧ step x y f ≤ 1.2 := by unfold step; constructor <;> linarith
theorem solution_stability (x y f u v g d e : ℝ) (a : |x-u| ≤ d)
    (b : |y-v| ≤ d) (c : |f-g| ≤ e) :
    |step x y f - step u v g| ≤ 0.998*d+0.0024*e := by
  rw [abs_le] at a b c ⊢
  unfold step
  constructor <;> linarith
theorem solution_overlap (x u v : ℝ) (h : 0 < x+u+v) :
    1-x/(x+u+v)=(u+v)/(x+u+v) := by field_simp; ring
theorem solution_loss (x u v r : ℝ) (h : 0 < x+u+v) (g : 0 ≤ r) :
    x/(x+u+v)-(x-r)/(x+u+v+r)=r*(2*x+u+v)/((x+u+v)*(x+u+v+r)) := by
  have e : 0 < x+u+v+r := by linarith
  field_simp
  ring

end BioProblems.Proofs.ProgenitorReproducibility
