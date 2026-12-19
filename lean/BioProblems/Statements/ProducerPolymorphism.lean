import Mathlib

/- Methods and Results, πC, πD, Eqs. (1)–(5), five stability cases.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3749558.1/PMC3749558.1.xml -/
namespace BioProblems.Statements.ProducerPolymorphism
noncomputable section

def benefit2 (x : ℝ) := (1-x)*(1/3)+x*(2/9)
def flow (x b c : ℝ) := x*(1-x)*(b-c)
theorem nonvacuous : benefit2 0 = 1/3 ∧ benefit2 1 = 2/9 ∧
    flow (1/2) (benefit2 (1/2)) (5/18) = 0 := by norm_num [flow,benefit2]

end
end BioProblems.Statements.ProducerPolymorphism
