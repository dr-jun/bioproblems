import BioProblems.Statements.TransplantWeightScaling
open BioProblems.Statements.TransplantWeightScaling

namespace BioProblems.Proofs.TransplantWeightScaling

/- PMC13093869 · Covariate and final model Eqs. 4–9, Model-Based Dosing Simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13093869/ -/
theorem solution_scaling (c q x y h : ℝ) (hh : 0<h) (hx : 0<x) (hy : 0<y) :
    traceRate (h^3*c) (h^3*q) (h^4*x) (h^4*y)=traceRate c q x y/h ∧
    h^3*c*(h^3*q)/(h^4*x*(h^4*y))=(c*q/(x*y))/h^2 := by
  unfold traceRate
  constructor <;> field_simp
theorem solution_positive (c q x y : ℝ) (hx : 0<x) (hy : 0<y) (hq : 0<q) :
    4*c*q/(x*y)<(traceRate c q x y)^2 := by
  have eq : (traceRate c q x y)^2-4*c*q/(x*y)=((c+q)/x-q/y)^2+4*q^2/(x*y) := by
    unfold traceRate
    field_simp
    ring
  apply sub_pos.mp
  rw [eq]
  positivity
theorem solution_integral (c q x y b u v : ℝ) (hc : 0<c)
    (h : 0=b-(c+q)*(u/x)+q*(v/y)) (g : 0=q*(u/x)-q*(v/y)) :
    u/x=b/c := by rw [eq_div_iff hc.ne']; linarith
theorem solution_clearance_groups (a r m h : ℝ) :
    ((a*h^3)*r)*m=a*(h^3*(r*m)) := by ring

end BioProblems.Proofs.TransplantWeightScaling
