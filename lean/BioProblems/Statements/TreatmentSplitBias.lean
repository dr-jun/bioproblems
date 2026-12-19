import Mathlib

/- eq:growth through eq:log, eq:chemo-lambda, eq:rad-lambda and schedules
   https://arxiv.org/src/2511.15932 -/
namespace BioProblems.Statements.TreatmentSplitBias
noncomputable section

def exposure (a b c x : ℝ) := 10*(1-x)*a+5*b+10*x*c
def effect (a b d : ℝ) := a*d+b*d^2

theorem nonvacuous : exposure 3 2 1 (1/4)>exposure 3 2 1 (1/2) := by norm_num [exposure]

end
end BioProblems.Statements.TreatmentSplitBias
