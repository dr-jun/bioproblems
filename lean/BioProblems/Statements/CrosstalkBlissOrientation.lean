import Mathlib

namespace BioProblems.Statements.CrosstalkBlissOrientation

/- PMC5325420 · Eqs. (1)–(5), Fig. 6B–C, Materials and Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC5325420/ -/
noncomputable def bliss (a b c : ℝ) := c-(a+b-a*b)
noncomputable def drive (v x y g k : ℝ) := v*(1-x)*y/(g*k+1-x)
theorem nonvacuous : bliss (1/2) (1/2) (3/4)=0 := by norm_num [bliss]

end BioProblems.Statements.CrosstalkBlissOrientation
