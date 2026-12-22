import Mathlib

namespace BioProblems.Statements.TwoCompartmentClock

/- PMC12794529 · Eqs. 1–4 and simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC12794529/ -/
noncomputable def central (C Q V U x y : ℝ) := -(C+Q)*x/V+Q*y/U
noncomputable def peripheral (Q V U x y : ℝ) := Q*x/V-Q*y/U
noncomputable def denom (C Q V U p : ℝ) :=
  p^2 + ((C+Q)/V + Q/U)*p + C*Q/(V*U)
theorem nonvacuous : denom 1 1 1 1 0 = 1 := by norm_num [denom]

end BioProblems.Statements.TwoCompartmentClock
