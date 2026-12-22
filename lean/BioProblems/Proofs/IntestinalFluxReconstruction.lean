import BioProblems.Statements.IntestinalFluxReconstruction
open BioProblems.Statements.IntestinalFluxReconstruction

namespace BioProblems.Proofs.IntestinalFluxReconstruction

/- PMC7007416 · Methods Equa, verapamil Table 1, epimer comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC7007416/ -/
theorem solution_flux {a c v f p z dz : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : v*dz+f*z=p*a*c) :
    p = (v*dz+f*z)/(a*c) ∧ (f*z/(a*c) < p ↔ 0 < v*dz) := by
  constructor
  · rw [eq_div_iff (by positivity : a*c ≠ 0)]
    linarith
  · rw [div_lt_iff₀ (by positivity : 0 < a*c)]
    constructor <;> intro he <;> linarith

theorem solution_exact_window {a c dt v z₀ z₁ outflow p : ℝ}
    (ha : 0 < a) (hc : 0 < c) (ht : 0 < dt)
    (h : v*(z₁-z₀)+outflow=p*a*c*dt) :
    p = (outflow+v*(z₁-z₀))/(a*c*dt) := by
  rw [eq_div_iff (by positivity : a*c*dt ≠ 0)]
  linarith

theorem solution_alias (p a c z v f dz u : ℝ)
    (h : v*dz+f*z=p*a*c) :
    v*(dz+u*a*c)+f*z=(p+u*v)*a*c := by linear_combination h

theorem solution_order : (195:ℝ)/208=15/16 ∧ (208:ℝ)/209 = 1-1/209 := by norm_num

end BioProblems.Proofs.IntestinalFluxReconstruction
