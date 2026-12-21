import Mathlib

namespace BioProblems.Statements.HaptotaxisPeak

/- eq:define_R, eq:PDEu, eq:PDEuatbary, eq:TWbaryori, eq:TWbary, eq:lotMETWred
   https://arxiv.org/src/2310.19933 -/

noncomputable def peakResidual (a c slope curv g : ℝ) := c*slope*curv-a*g
noncomputable def peak (y : ℝ) := -y^4

theorem nonvacuous : peakResidual (1/10) 1 (1/20) (-2) (-1) = 0 := by
  norm_num [peakResidual]

end BioProblems.Statements.HaptotaxisPeak
