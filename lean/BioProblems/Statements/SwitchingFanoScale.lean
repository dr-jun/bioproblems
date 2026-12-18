import Mathlib

namespace BioProblems.Statements.SwitchingFanoScale

noncomputable section

/- PMC6659620, Eqs. (7)–(9). x,y are slow and fast survival factors. c = σ(μE−μM)/α₀. -/
def printed (c x y : ℝ) := c*(1/x-1/y)
def corrected (c x y : ℝ) := |c*(x-y)|
def fano (n m c x y : ℝ) := 1-m/n + n*(n-1)/m*(c*(x-y))^2
def recovered (n m f : ℝ) := (f-1+m/n)*m/(n*(n-1))

theorem nonvacuous : fano 4 (3/2) (1/2) (1/2) (1/4) = 3/4 := by
  norm_num [fano]

end

end BioProblems.Statements.SwitchingFanoScale
