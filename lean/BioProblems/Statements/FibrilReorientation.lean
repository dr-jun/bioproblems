import Mathlib

namespace BioProblems.Statements.FibrilReorientation

/- §§2.1–2.5, Eqs. (1)–(14), Results §§3.1–3.4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10705683.1/PMC10705683.1.xml -/

noncomputable def normSq (a b x : ℝ) := a^2+b^2+2*a*b*x
theorem nonvacuous : normSq (1/2) (1/2) (-1) = 0 := by norm_num [normSq]

end BioProblems.Statements.FibrilReorientation
