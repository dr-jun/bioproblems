import Mathlib

namespace BioProblems.Statements.EmtSignedUpdates

/- PMC12615684 · Modeling transcriptional perturbations, Eqs. (1)–(3), 26 nodes and 100 edges · https://pmc.ncbi.nlm.nih.gov/articles/PMC12615684/ -/
noncomputable def spinDelta (s h : ℝ) := 2*s*h
noncomputable def energy (x y h g u : ℝ) := -u*x*y-h*x-g*y
noncomputable def variance (a d w : ℝ) := a^2*w+d^2*(1-a^2)

theorem nonvacuous : spinDelta 1 1 = 2 ∧ -spinDelta 1 1 < 0 ∧ energy (-1) 1 0 0 1 > energy 1 1 0 0 1 := by
  norm_num [spinDelta,energy]

end BioProblems.Statements.EmtSignedUpdates
