import Mathlib

/- Eqs. (11)–(15), (19)–(22) and Theorem 1
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13719735.1/PMC13719735.1.xml -/
namespace BioProblems.Statements.ControllerGradientProjection
noncomputable section

def directionalMoment (v t : ℝ) := v*(t-t^2)
theorem nonvacuous : directionalMoment 1 (1/2)=1/4 := by norm_num [directionalMoment]

end
end BioProblems.Statements.ControllerGradientProjection
