import Mathlib

namespace BioProblems.Statements.VascularScales

/- PMC8668387 · Methods, equations 1–4, multivariable discrimination · https://pmc-oa-opendata.s3.amazonaws.com/PMC8668387.1/PMC8668387.1.xml -/
noncomputable def normalizedBranchError (p a b : ℝ) := (p^3-a^3-b^3)/p^3

theorem nonvacuous : normalizedBranchError 2 1 1 = 3/4 := by norm_num [normalizedBranchError]

end BioProblems.Statements.VascularScales
