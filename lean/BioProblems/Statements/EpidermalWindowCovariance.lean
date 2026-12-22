import Mathlib

namespace BioProblems.Statements.EpidermalWindowCovariance

/- PMC6214709 · Fig. 2B–C, STAR Methods, variance correction for overlapping windows · https://pmc.ncbi.nlm.nih.gov/articles/PMC6214709/ -/
noncomputable def centered (n v c : ℝ) := v-(n*v+n*(n-1)*c)/n^2
noncomputable def adjust (n v c r : ℝ) := n/(n-1)*centered n v c/(1-r)
theorem nonvacuous : adjust 4 2 1 (1/2) = 2 := by norm_num [adjust,centered]

end BioProblems.Statements.EpidermalWindowCovariance
