import Mathlib

/- nondim-model, nondim-noflux, thm:tumour-free-threshold, prop:coexistence-equilibria
   https://arxiv.org/src/2607.03813 -/
namespace BioProblems.Statements.TumourImmuneInvasion
noncomputable section

def growthMode (s d D q : ℝ) := 1-s/d-D*q
def signal (a g x : ℝ) := x*(a+g*(1-x))
def polyCo (s t d b a g l x : ℝ) :=
  (s-(d+b*x)*(1-x))*(l+signal a g x)+t*signal a g x

theorem nonvacuous : growthMode 2 1 1 0 < 0 ∧ polyCo 0.5 0 1 0 1 0 1 0.5 = 0 := by
  norm_num [growthMode,polyCo,signal]

end
end BioProblems.Statements.TumourImmuneInvasion
