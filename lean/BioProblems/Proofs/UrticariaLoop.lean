import BioProblems.Statements.UrticariaLoop
open BioProblems.Statements.UrticariaLoop

namespace BioProblems.Proofs.UrticariaLoop

/- PMC10696082, Eqs 4–13 and Figs. 1–3 · https://doi.org/10.1038/s43856-023-00404-8 -/
theorem solution_peak (c b x y : ℝ) (hc : 0<c) (hx : 0≤x) (hy : x<y) :
    gain c b y < gain c b x := by
  have hp : 0<y := by linarith
  have he : gain c b x - gain c b y = (y-x)*(c*(x+y)+2*(x^2+x*y+y^2)) := by
    unfold gain
    ring
  apply sub_pos.mp
  rw [he]
  have hg : 0<y-x := by linarith
  positivity
theorem solution_leakage (g c x : ℝ) (hg : 0<g) (hc : 0<c) :
    c*x*(1-x/g) ≤ c*g/4 := by
  field_simp
  nlinarith [mul_nonneg hc.le (sq_nonneg (2*x-g))]
theorem solution_scaling (z c x t : ℝ) (hz : z ≠ 0) :
    c/z*(z*x-z*t) = c*(x-t) := by field_simp

end BioProblems.Proofs.UrticariaLoop
