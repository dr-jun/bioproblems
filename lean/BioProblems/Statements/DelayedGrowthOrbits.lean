import Mathlib

/- Eqs. (1)–(6), Criteria for model assessment (8)–(15) and discussion.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5339962.1/PMC5339962.1.xml -/
namespace BioProblems.Statements.DelayedGrowthOrbits
noncomputable section

def Logistic (K V r t w : ℝ) := K / (1+(K/V-1)*Real.exp (r*(w-t)))
def LogG (L a b t w : ℝ) := L+a*(1-Real.exp (b*(w-t)))

theorem nonvacuous : Logistic 2 1 1 0 0 = 1 := by norm_num [Logistic]

end
end BioProblems.Statements.DelayedGrowthOrbits
