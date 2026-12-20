import Mathlib

/- Iprima–Icauchy, HPconst–HPsigz, Wellposedness, Optimum and nc.
   https://arxiv.org/src/2407.18162 -/
namespace BioProblems.Statements.FiveFieldTracking
noncomputable section

def box (p b u M : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ M ∧ ∀ v : ℝ, 0 ≤ v → v ≤ M → 0 ≤ (p+b*u)*(v-u)
theorem nonvacuous : box (-1) 2 (1/2) 1 := by norm_num [box]

end
end BioProblems.Statements.FiveFieldTracking
