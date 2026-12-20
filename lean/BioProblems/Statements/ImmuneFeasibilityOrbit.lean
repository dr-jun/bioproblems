import Mathlib

/- Kuznetsov equations (1a)–(3b), practical identifiability (4), fitted quantities and prediction error.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9522842.1/PMC9522842.1.xml -/
namespace BioProblems.Statements.ImmuneFeasibilityOrbit
noncomputable section

def Effector (s d r m g x y : ℝ) := s - (d + m*y - r*y/(g+y))*x

theorem nonvacuous : Effector 1 1 2 1 1 1 1 = 0 := by norm_num [Effector]

end
end BioProblems.Statements.ImmuneFeasibilityOrbit
