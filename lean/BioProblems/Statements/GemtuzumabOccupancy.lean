import Mathlib

namespace BioProblems.Statements.GemtuzumabOccupancy

noncomputable section

/- PMC3168467, Eqs. (1)–(3). j is the net binding flux, p the receptor supply. -/
def freeRate (j p e r : ℝ) := -j + p - e*r
def boundRate (j i b : ℝ) := j - i*b
def approxRate (p i t : ℝ) := p - i*t
def bias (p e i r b : ℝ) := (p-e*r-i*b) - approxRate p i (r+b)

theorem nonvacuous : freeRate 9 10 1 1 = 0 ∧ boundRate 9 1 9 = 0 ∧
    bias 10 1 2 1 9 = 1 := by norm_num [freeRate, boundRate, bias, approxRate]

end

end BioProblems.Statements.GemtuzumabOccupancy
