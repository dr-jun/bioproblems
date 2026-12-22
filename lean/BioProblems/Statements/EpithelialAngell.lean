import Mathlib

namespace BioProblems.Statements.EpithelialAngell

/- 2306.07250 · LaTeX MCTprediction, Fig. mct_sim_comp and RFOT fits -/
noncomputable def angellSlope (g c x : ℝ) := g/(x*(1-c*x))
theorem nonvacuous : angellSlope (3/2) 1 (1/2)=6 := by norm_num [angellSlope]

end BioProblems.Statements.EpithelialAngell
