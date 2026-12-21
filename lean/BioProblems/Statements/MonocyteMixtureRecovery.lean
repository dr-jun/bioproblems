import Mathlib

namespace BioProblems.Statements.MonocyteMixtureRecovery

/- Methods, cytokine inference from DN, SP and DP, four displayed equations and median rule
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4359163.1/PMC4359163.1.xml -/

noncomputable def mix (a b c : ℝ) := (2*a+b+c)/4
noncomputable def center (a b c : ℝ) := (a+b+c)/3
theorem nonvacuous : mix 1 1 1=1 ∧ center 1 1 1=1 := by norm_num [mix,center]

end BioProblems.Statements.MonocyteMixtureRecovery
