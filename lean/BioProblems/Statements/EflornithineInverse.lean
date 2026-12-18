import Mathlib

namespace BioProblems.Statements.EflornithineInverse

noncomputable section

/- PMC4791487 · 10.1007/s10928-016-9467-z
   Case Study 1, Fig. 2 and Eqs. (15)–(17). -/
-- p, t, b denote plasma, tissue and bound concentrations.
-- s = Rmax/Vc, k and l are association and dissociation constants.
def binding (k l s p b : ℝ) := k*p*(s-b)-l*b
def tissue (q v p t : ℝ) := q/v*p-q/v*t
def plasma (u c q v p t j : ℝ) := u/v - (c/v+q/v)*p + q/v*t - j
def inputRate (c q v p t j dp : ℝ) := v*(dp+j)+c*p+q*(p-t)
def occupancy (k l s p : ℝ) := k*p*s/(k*p+l)

theorem nonvacuous :
    binding 2 1 3 1 2 = 0 ∧ tissue 1 4 1 1 = 0 ∧ plasma 3 3 1 2 1 1 0 = 0 := by
  norm_num [binding, tissue, plasma]

end

end BioProblems.Statements.EflornithineInverse
