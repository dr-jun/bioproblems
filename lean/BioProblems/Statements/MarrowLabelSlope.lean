import Mathlib

namespace BioProblems.Statements.MarrowLabelSlope

noncomputable section

/- PMC5802720 · 10.1038/s41467-017-02376-5
   Methods, Measuring the proportion of cells entering S phase per hour, and Equa on days 18–24. -/
def labelled (s n r t : ℝ) := s+r*n*t
def raw (s n r t : ℝ) := labelled s n r t/(n*t)
def centered (s n r t : ℝ) := (labelled s n r t - labelled s n r 0)/(n*t)
def displaced (x y z p : ℝ) := 36*p*(x+2*y+z)-(z-x)

theorem nonvacuous : labelled 10 100 (1/50) 1 = 12 ∧
    centered 10 100 (1/50) 1 = 1/50 := by
  norm_num [labelled, centered]

end

end BioProblems.Statements.MarrowLabelSlope
