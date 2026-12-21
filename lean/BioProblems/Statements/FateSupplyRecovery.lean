import Mathlib

namespace BioProblems.Statements.FateSupplyRecovery

/- eq.reaction.field, eq.bifurcation.param, eq.mf.oscillations, eq.mf.eigenvalues, spatial and clone analyses
   https://arxiv.org/src/1901.03903 -/

noncomputable def growth (x h : ℝ) := (2*h-1)*x
noncomputable def support (x h p y m : ℝ) := (1+m)*p-y-h*x

theorem nonvacuous : growth 2 (1/2)=0 ∧ support 2 (1/2) 1 1 1=0 := by
  norm_num [growth,support]

end BioProblems.Statements.FateSupplyRecovery
