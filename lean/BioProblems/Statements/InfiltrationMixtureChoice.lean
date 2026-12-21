import Mathlib

namespace BioProblems.Statements.InfiltrationMixtureChoice

/- Methods, lymphocyte classification and spatial statistics, XML formula images 1–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4305416.1/PMC4305416.1.xml -/

noncomputable def bic (L d logN : ℝ) := -2*L+d*logN
noncomputable def radius (x y : ℝ) := x^2+y^2
theorem nonvacuous : bic 0 2 1 < bic 0 5 1 := by norm_num [bic]

end BioProblems.Statements.InfiltrationMixtureChoice
