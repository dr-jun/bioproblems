import Mathlib

namespace BioProblems.Statements.UptakeKineticsIdentifiability

/- PMC12327372 · Eq. 1, Figs. 3 and 4, single-cell trajectories and bulk expression · https://pmc.ncbi.nlm.nih.gov/articles/PMC12327372/ -/
noncomputable def covariance (p u v : ℝ) : ℝ := p*u-p*(p*u+(1-p)*v)
noncomputable def mixture (p x y : ℝ) := p*x+(1-p)*y
noncomputable def smoothCov (t : ℝ) : ℝ :=
  ((3-2)*(2+(1-2*t)-2) + (1-2)*(2-(1-2*t)-2))/2
theorem nonvacuous : covariance (1/2) (3/4) (1/4) = 1/8 := by norm_num [covariance]

end BioProblems.Statements.UptakeKineticsIdentifiability
