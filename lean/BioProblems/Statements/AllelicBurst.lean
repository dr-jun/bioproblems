import Mathlib

/- Methods, intrinsic noise and b,f displays, turnover Eqs. (1)–(2), Nanog calibration.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7299619.1/PMC7299619.1.xml -/
namespace BioProblems.Statements.AllelicBurst
noncomputable section

def size (m h : ℝ) := h*m-1
def bursts (m h g : ℝ) := m*g/size m h
def obs (r i j : ℝ) := 1/(i*(1+r*j))
theorem nonvacuous : bursts 4 (3/4) 1 = 2 ∧ obs 1 (1/2) 1 = 1 := by
  norm_num [bursts,size,obs]

end
end BioProblems.Statements.AllelicBurst
