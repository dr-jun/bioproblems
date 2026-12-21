import Mathlib

namespace BioProblems.Statements.DoxorubicinOccupancy

/- PMC6533104, (3)–(9), (12), heart and tumour simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6533104.1/PMC6533104.1.xml -/

noncomputable def cellTotal (n k x : ℝ) := x+n*x/(k+x)

theorem nonvacuous : cellTotal 2 1 1 = cellTotal (9/2) 1 (1/2) := by
  norm_num [cellTotal]

end BioProblems.Statements.DoxorubicinOccupancy
