import Mathlib

/- stationarity_partials, convexity_proof, prop:pointwise_minimizers and affine comparison.
   https://arxiv.org/src/2609.11213 -/
namespace BioProblems.Statements.SaturatedChannels
noncomputable section

def H (a φ x : ℝ) := a*x+φ*x/(1+x)
def optimal (a φ M x : ℝ) := x ∈ Set.Icc 0 M ∧
  ∀ y ∈ Set.Icc (0:ℝ) M, y ≠ x → H a φ x < H a φ y
theorem nonvacuous : H 1 (-4) 1 = -1 ∧ H 1 (-4) 2 = -(2/3) := by
  norm_num [H]

end
end BioProblems.Statements.SaturatedChannels
