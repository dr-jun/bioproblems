import Mathlib

namespace BioProblems.Statements.MdmDelaySpectrum

/- PMC7072921, Table 1, §3.2 and Figs. 5–6, delay characteristic equation · https://pmc.ncbi.nlm.nih.gov/articles/PMC7072921/ -/
noncomputable def delayPoly (r q d w t x : ℝ) : ℝ :=
  (d^2+x)*((r-x)^2+q^2*x)-w^2-t^2*x
theorem nonvacuous : delayPoly 1 2 1 2 1 0 < 0 ∧ delayPoly 1 2 1 2 1 1 > 0 := by
  norm_num [delayPoly]

end BioProblems.Statements.MdmDelaySpectrum
