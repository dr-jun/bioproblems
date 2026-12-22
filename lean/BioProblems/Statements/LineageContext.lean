import Mathlib

namespace BioProblems.Statements.LineageContext

/- 2610.40447 · Lineage inpainting, randomized-order metric propositions, binary energy expansion and feature-table bias–variance; synthetic fork and PEtracer -/
noncomputable def mass (a x y z : ℝ) := (1+a*x*y*z)/8
theorem nonvacuous : mass 1 1 1 1 = 1/4 ∧ mass 1 (-1) 1 1 = 0 := by norm_num [mass]

end BioProblems.Statements.LineageContext
