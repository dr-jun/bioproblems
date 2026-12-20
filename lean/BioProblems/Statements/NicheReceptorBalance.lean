import Mathlib

/- Methods (1a)–(1d), (2a)–(2d), (3a)–(3b), (4a)–(4b).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6057462.1/PMC6057462.1.xml -/
namespace BioProblems.Statements.NicheReceptorBalance
noncomputable section

def demand (g c h T x : ℝ) := g*x+c*x*T/(h+c*x)
theorem nonvacuous : demand 1 1 1 2 1 = 2 := by norm_num [demand]

end
end BioProblems.Statements.NicheReceptorBalance
