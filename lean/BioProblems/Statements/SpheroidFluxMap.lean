import Mathlib

/- Eqs. 2.1–2.14 and 3.1–3.6, passive and carrier transport, single cell vs effective tissue.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7061947.1/PMC7061947.1.xml -/
namespace BioProblems.Statements.SpheroidFluxMap
noncomputable section

def sink (v k x : ℝ) := v*x/(x+k)
def flux (q x y : ℝ) := q*(y-x)
theorem nonvacuous : sink 2 1 1 = flux 1 1 2 := by norm_num [sink,flux]

end
end BioProblems.Statements.SpheroidFluxMap
