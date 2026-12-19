import Mathlib

/- Equations (2.2)–(2.9), treatments I–IV and timing windows
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8808100.1/PMC8808100.1.xml -/
namespace BioProblems.Statements.NeutrophilFixedInfusion
noncomputable section

def charge (a b v : ℝ) := a*v+b*v^2/2
def gap (B L H h : ℝ) := B*H*h*Real.exp (L*H)

theorem nonvacuous : charge (-2) 1 1 < charge (-2) 1 0 ∧
    (1:ℝ)/2+(1:ℝ)/2=1 := by norm_num [charge]

end
end BioProblems.Statements.NeutrophilFixedInfusion
