import Mathlib

namespace BioProblems.Statements.TumorRmsBifurcation

/- PMC4022610 · Eq. 1, Fig. 1, Methods and expression grouping · https://pmc.ncbi.nlm.nih.gov/articles/PMC4022610/ -/
noncomputable def dispersion (x y : ℝ) := ((x-(x+y)/2)^2+(y-(x+y)/2)^2)/2

theorem nonvacuous : dispersion 2 3 = 1/4 := by norm_num [dispersion]

end BioProblems.Statements.TumorRmsBifurcation
