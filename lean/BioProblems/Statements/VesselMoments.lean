import Mathlib

namespace BioProblems.Statements.VesselMoments

/- 2108.11640 · Anderson–Chaplain model, Eq e:persist, TABC · https://arxiv.org/src/2108.11640 -/
noncomputable def gaussianValue (x y u v : ℝ) :=
  Real.exp (-((x-u)^2+(y-v)^2)/2)
theorem nonvacuous : gaussianValue 2 3 2 3 = 1 := by norm_num [gaussianValue]

end BioProblems.Statements.VesselMoments
