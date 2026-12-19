import Mathlib

/- Sections 3.1–3.3, ARX (15), Simeoni (18) and SDC (19)–(20)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11852421.1/PMC11852421.1.xml -/
namespace BioProblems.Statements.TumourEradicationReach
noncomputable section

def viable (v H : ℝ) := v*Real.exp H
def firstLag (a b x y : ℝ) := a*x+b*y
theorem nonvacuous : viable 1 0=1 ∧ firstLag 2 1 1 0=2 := by norm_num [viable,firstLag]

end
end BioProblems.Statements.TumourEradicationReach
