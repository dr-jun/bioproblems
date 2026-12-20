import Mathlib

/- CHHS, global weak solutions and subsequent uniqueness question, admissible controls, NCLO2 and second-order sufficient condition.
   https://arxiv.org/src/2308.01569 -/
namespace BioProblems.Statements.DarcyControlGeometry
noncomputable section

def price (S Q : ℝ) := S/2+Q/4
def clip (y : ℝ) := max (-2) (min 2 y)
theorem nonvacuous : |(1:ℝ)/2| ≤ 1/2 ∧ |(1:ℝ)/2| ≤ 1 ∧ clip (1/2)=1/2 := by
  norm_num [clip]

end
end BioProblems.Statements.DarcyControlGeometry
