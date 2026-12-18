import Mathlib

/- Eqs. (1), (3)–(5), (13)–(17), Fig. 5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10552906.1/PMC10552906.1.xml -/
namespace BioProblems.Statements.HerTwoDoseEnergy
noncomputable section

def energy (x y : ℝ) := x^2+y^2
theorem nonvacuous : energy 1 0 > energy (3/4) (1/2) ∧ (1:ℝ) < 3/4+1/2 := by
  norm_num [energy]

end
end BioProblems.Statements.HerTwoDoseEnergy
