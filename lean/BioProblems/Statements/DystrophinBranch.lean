import Mathlib

/- Eqs. (1)–(9), stability and bifurcation sections
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11561087.1/PMC11561087.1.xml -/
namespace BioProblems.Statements.DystrophinBranch
noncomputable section

def det (k l r K f T : ℝ) := l*r*T/K - f*k*T
def printed (k l r K f T : ℝ) := l*r*T/K + f*k*T

theorem nonvacuous : -1*(2:ℝ)-2*(-1) = 0 ∧ 2*(1-2)-2*(-1) = (0:ℝ) := by norm_num

end
end BioProblems.Statements.DystrophinBranch
