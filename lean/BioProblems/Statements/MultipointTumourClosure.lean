import Mathlib

/- (1.1)–(1.5), (2.1), Theorems 2.1–2.2, Condition 3.1, Theorem 3.1 and §§4–7
   https://arxiv.org/src/1902.10203 -/
namespace BioProblems.Statements.MultipointTumourClosure
noncomputable section

def mpClosure (a b h z : ℝ) := z = b + a * (z+h)
def fixedPoint (x y z : ℝ) : Prop :=
  x*(4-x-y-z) = 0 ∧ y*(1-y-x/4) = 0 ∧ z*(6*x/(1+x)-x-2) = 0

theorem nonvacuous : fixedPoint 1 (3/4) (9/4) ∧ fixedPoint 2 (1/2) (3/2) := by
  norm_num [fixedPoint]

end
end BioProblems.Statements.MultipointTumourClosure
