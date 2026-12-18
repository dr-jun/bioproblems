import Mathlib

namespace BioProblems.Statements.PluripotentBurstMoments

noncomputable section

/- PMC3861442, Eqs. (1)–(2). Two fixed equal allele rates g, independent bursts with raw moments m and q. -/
def drift (g k m x : ℝ) := 2*g*m-k*x
def second (g k m q x y : ℝ) := 2*g*(2*m*x+q)+k*(x-2*y)
def BurstBalanced (g k m q x y : ℝ) := drift g k m x = 0 ∧ second g k m q x y = 0

theorem nonvacuous : BurstBalanced 1 2 2 6 2 8 := by
  norm_num [BurstBalanced, drift, second]

end

end BioProblems.Statements.PluripotentBurstMoments
