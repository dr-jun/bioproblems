import Mathlib

namespace BioProblems.Statements.ClonalDispersion

/- PMC13644795 · Fig 5F and diversity score, 30 principal components, peak entropy · https://pmc-oa-opendata.s3.amazonaws.com/PMC13644795.1/PMC13644795.1.xml -/
noncomputable def radius (n : ℕ) (r : Fin n → ℝ) := (∑ i, r i)/(n:ℝ)
theorem nonvacuous : radius 2 ![1,1] = 1 := by norm_num [radius,Fin.sum_univ_two]

end BioProblems.Statements.ClonalDispersion
