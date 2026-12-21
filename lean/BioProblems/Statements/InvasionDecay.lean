import Mathlib

namespace BioProblems.Statements.InvasionDecay

/- TI-model, Reg-initial, bdd-sol., main theorem R5, exp-convergence-u-z and Section 4
   https://arxiv.org/src/1604.03898 -/

noncomputable def invasionRate (lam m : ℝ) := min lam (m/3)
noncomputable def zeroMode (m z t : ℝ) := m + (z-m)*Real.exp (-t)
theorem nonvacuous : invasionRate 2 6 = 2 ∧ zeroMode 2 5 0 = 5 := by
  norm_num [invasionRate,zeroMode]

end BioProblems.Statements.InvasionDecay
