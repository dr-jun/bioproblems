import Mathlib

/- Eqs. (1), (3)–(5), (8)–(16), Theorems 1–2, Figures 3–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4129922.1/PMC4129922.1.xml -/
namespace BioProblems.Statements.SuppressedImmuneTiming
noncomputable section

def immuneCost (w p x : ℝ) := w*x^2+p*x
theorem nonvacuous : immuneCost 1 (-1) (1/2) = -1/4 := by norm_num [immuneCost]

end
end BioProblems.Statements.SuppressedImmuneTiming
