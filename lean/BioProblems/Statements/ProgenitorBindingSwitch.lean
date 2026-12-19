import Mathlib

/- Eqs. (1)–(11), CSF stimulation and Figs. 5–8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6153365.1/PMC6153365.1.xml -/
namespace BioProblems.Statements.ProgenitorBindingSwitch
noncomputable section

def boundMass (k i x : ℝ) := x + k*i*x/(1+k*x)
def gainWeight (k i x : ℝ) := (1+k*x)^2 + k*i

theorem nonvacuous : boundMass 2 1 (1/2) = 1 ∧
    gainWeight 2 1 (1/2) = 6 ∧ (0:ℝ)<1/2 := by
  norm_num [boundMass, gainWeight]

end
end BioProblems.Statements.ProgenitorBindingSwitch
