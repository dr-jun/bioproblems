import Mathlib

namespace BioProblems.Statements.FolliclePhaseGeometry

/- PMC12118625, Eqs 1–6 and binary phase score in Materials and Methods · https://doi.org/10.1126/sciadv.adt2771 -/
def sqdist (x y a b : ℝ) := (x-a)^2+(y-b)^2
theorem nonvacuous : sqdist 1 0 0 1=2 := by norm_num [sqdist]

end BioProblems.Statements.FolliclePhaseGeometry
