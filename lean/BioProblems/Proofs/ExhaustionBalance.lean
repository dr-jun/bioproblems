import BioProblems.Statements.ExhaustionBalance
open BioProblems.Statements.ExhaustionBalance

namespace BioProblems.Proofs.ExhaustionBalance

/- PMC13541251, Eqs 1–9 and spatial response analysis · https://doi.org/10.1371/journal.pcbi.1014690 -/
theorem solution_transfer (x y z u v : ℝ) :
    (x-u)+(y+u-v)+(z+v)=x+y+z := by ring
theorem solution_inverse (x a k j : ℝ) (hx : 0<x) (ha : 0<a) (hk : 0≤k) (hj : 0≤j) :
    1/burden x a k j=(1/x+k*j)/a := by
  unfold burden
  field_simp
theorem solution_response (x a k j : ℝ) (hx : 0<x) (hk : 0≤k) (hj : 0≤j) :
    burden x a k j < x ↔ a < 1+k*x*j := by
  rw [burden,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_iff_right₀ hx
theorem solution_invariance (k t x : ℝ) (h : 0≤k) (ht : 0≤t) (hx : 0<x) :
    0 < burden x 1 k t := by unfold burden; positivity

end BioProblems.Proofs.ExhaustionBalance
