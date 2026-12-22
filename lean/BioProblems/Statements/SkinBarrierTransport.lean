import Mathlib

namespace BioProblems.Statements.SkinBarrierTransport

/- PMC12212249 · Eqs. (4)–(7), barrier measurements and permeability · https://pmc.ncbi.nlm.nih.gov/articles/PMC12212249/ -/
noncomputable def perm (d i j b t : ℝ) := d*(j-i)/(4*t*(i-b))
noncomputable def level (x y h u z : ℝ) := x-y*z*(2*h-z)/(2*u)

theorem nonvacuous : perm 4 1 2 0 1 = 1 := by norm_num [perm]

end BioProblems.Statements.SkinBarrierTransport
