import Mathlib

/- Equations 1–11 and time-dependent model in Methods
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8224376.1/PMC8224376.1.xml -/
namespace BioProblems.Statements.CortisolPumpCalibration
noncomputable section

def moveC (a k A B D C : ℝ) := B*C+a*D*(B-A)/(a-k)
def loss (n S : ℝ) := S/n

theorem nonvacuous : moveC 2 1 (1/4) (1/2) 1 1=1 := by norm_num [moveC]

end
end BioProblems.Statements.CortisolPumpCalibration
