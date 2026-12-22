import Mathlib

namespace BioProblems.Statements.EpithelialChannelFront

/- PMC13518239 · Eqs. (4)–(7), Fig. 1 and 1D channel boundary conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC13518239/ -/
noncomputable def rate (g r d : ℝ) := g*r*(1-r)*(r-d)
noncomputable def stress (f a : ℝ) (y : ℝ) := -f*y+a

theorem nonvacuous : rate 1 (1/2) (1/2) = 0 := by norm_num [rate]

end BioProblems.Statements.EpithelialChannelFront
