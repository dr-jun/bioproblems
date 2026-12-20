import Mathlib

/- Eq. (1), Cases 1–3 and primary response, Eqs. (2)–(10).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10409909.1/PMC10409909.1.xml -/
namespace BioProblems.Statements.RadioImmuneFold
noncomputable section

def response (w L k s : ℝ) := w*L/(1+k*s*L)
def foldPoly (x : ℝ) := 3*x^5 - 5*x^3 + 2
theorem nonvacuous : response 1 1 1 1 = 1/2 ∧ foldPoly 1 = 0 := by
  norm_num [response,foldPoly]

end
end BioProblems.Statements.RadioImmuneFold
