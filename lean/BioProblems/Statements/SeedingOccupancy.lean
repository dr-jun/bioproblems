import Mathlib

namespace BioProblems.Statements.SeedingOccupancy

/- PMC4577840 · Quantification of intrathymic niches and Statistical analysis, missing-tag simulation · https://pmc-oa-opendata.s3.amazonaws.com/PMC4577840.1/PMC4577840.1.xml -/
noncomputable def absentMean (n : ℕ) (p : Fin n → ℝ) (k : ℕ) :=
  ∑ i, (1-p i)^k
theorem nonvacuous : absentMean 2 (fun _ => 1/2) 2 = 1/2 := by
  norm_num [absentMean,Fin.sum_univ_two]

end BioProblems.Statements.SeedingOccupancy
