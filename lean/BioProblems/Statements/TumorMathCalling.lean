import Mathlib

namespace BioProblems.Statements.TumorMathCalling

/- PMC6065409 · Methods Eqs. (1)–(3),(8)–(10), Figs. 3 and 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6065409/ -/
noncomputable def cdfPart (v u f : ℝ) := v*(1/u-1/f)/2
noncomputable def printed (x y : ℝ) := |x| + (|x|+|y|)
noncomputable def transport (x y : ℝ) := |x| + |x+y|

theorem nonvacuous : cdfPart (1/8) (1/10) (1/2) = 1/2 := by norm_num [cdfPart]

end BioProblems.Statements.TumorMathCalling
