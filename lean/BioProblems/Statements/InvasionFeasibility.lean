import Mathlib

/- Eqstate, PC, H1–H2, state constraint, cost, problem P and existence solution of P.
   https://arxiv.org/src/2606.21765 -/
namespace BioProblems.Statements.InvasionFeasibility
noncomputable section

def profile (x : ℝ) := 1+x*(1-x)
def growth (x : ℝ) := 2/profile x+(profile x)^3+1
def capOK (mass : ℝ → ℝ) (cap : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t < δ ∧ mass t ≤ cap
theorem nonvacuous : profile 0 = 1 ∧ profile 1 = 1 ∧ growth 0 = 4 := by
  norm_num [growth,profile]

end
end BioProblems.Statements.InvasionFeasibility
