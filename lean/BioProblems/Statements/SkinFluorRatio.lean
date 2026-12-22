import Mathlib

namespace BioProblems.Statements.SkinFluorRatio

/- PMC3183248 · Methods Eq 1, in vivo quantification and spectral detection · https://pmc-oa-opendata.s3.amazonaws.com/PMC3183248.1/PMC3183248.1.xml -/
noncomputable def ratio (a b c : ℝ) := (a-b)/c
noncomputable def cal (a b c d x : ℝ) := (a*x+b)/(c*x+d)
theorem nonvacuous : ratio 4 2 1 = 2 ∧ ratio 8 4 2 = 2 := by norm_num [ratio]

end BioProblems.Statements.SkinFluorRatio
