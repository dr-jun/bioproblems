import Mathlib

/- NewSystem, optimal growth theorem, blow-up limit, rigidity, joint blowup and equality of regular sets
   https://arxiv.org/src/2610.37144 -/
namespace BioProblems.Statements.NutrientInterfaceRigidity
noncomputable section

def profileScale (g b : ℝ) := 2+g*b
theorem nonvacuous : profileScale (1/2) 4 = 4 := by norm_num [profileScale]

end
end BioProblems.Statements.NutrientInterfaceRigidity
