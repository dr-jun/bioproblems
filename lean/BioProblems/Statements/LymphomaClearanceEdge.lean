import Mathlib

/- Eqs. (1), (7)–(11), Table 1 and Proposition 1
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13838791.1/PMC13838791.1.xml -/
namespace BioProblems.Statements.LymphomaClearanceEdge
noncomputable section

def alpha : ℝ := 1636/1000
def delta : ℝ := 3743/10000
def gain (x : ℝ) := (1131:ℝ)/1000/(x+2019/100)-311/100000
theorem nonvacuous : delta*alpha/delta = alpha ∧
    (alpha-4908/10000)/(7/10)=alpha := by norm_num [alpha,delta]

end
end BioProblems.Statements.LymphomaClearanceEdge
