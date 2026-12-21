import Mathlib

namespace BioProblems.Statements.AorticModeThreshold

/- Continuous model of the dorsal aorta, Eqs. (8)–(24), experimental comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8085226.1/PMC8085226.1.xml -/

noncomputable def planeMinor (a b p m C : ℝ) :=
  (a+b*m^2+p*(m-1)+C)*(a+b)*m-m*(a+b*m)^2
noncomputable def threshold (a b m C : ℝ) := -(a*b*(m-1)/(a+b))-C/(m-1)
theorem nonvacuous : planeMinor 3 1 0 4 0 > 0 ∧ planeMinor 3 1 (-5/2) 4 0 < 0 := by
  norm_num [planeMinor]

end BioProblems.Statements.AorticModeThreshold
