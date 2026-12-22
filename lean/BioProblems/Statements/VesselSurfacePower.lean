import Mathlib

namespace BioProblems.Statements.VesselSurfacePower

/- PMC7449690, shear stress, immersed boundary and membrane model, equations (1)–(9) · https://pmc.ncbi.nlm.nih.gov/articles/PMC7449690/ -/
noncomputable def energy (x y g c : ℝ) : ℝ :=
  g/4*((x+y)^2+2*(x+y)-2*((1+x)*(1+y)-1)+c*((1+x)*(1+y)-1)^2)
theorem nonvacuous : energy 0 0 1 1 = 0 := by norm_num [energy]

end BioProblems.Statements.VesselSurfacePower
