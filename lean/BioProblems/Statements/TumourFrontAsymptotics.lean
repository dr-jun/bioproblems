import Mathlib

namespace BioProblems.Statements.TumourFrontAsymptotics

/- arXiv 1910.11502, analytical solutions, three-zone ansatz, rel:2d3, rel:3d3, frel1, frel3
   https://arxiv.org/src/1910.11502 -/

noncomputable def shellCorrection (k T q : ℝ) := k*(T^3-2*q^3)/(6*T)
noncomputable def speedCorrection (k T q : ℝ) := shellCorrection k T q-k*(T-q)^2/2

theorem nonvacuous : speedCorrection 1 3 1 < 0 ∧ speedCorrection 1 2 1 = 0 := by
  norm_num [speedCorrection, shellCorrection]

end BioProblems.Statements.TumourFrontAsymptotics
