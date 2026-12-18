import Mathlib

namespace BioProblems.Statements.FlashDoseWeight

noncomputable section

/- PMC9305944 · 10.1002/mp.15459
   Triggering FLASH, displays 0001–0003, Parameters and Fig. 6a. -/
-- d is the dose increment in a window of duration t > 0.
def triggered (d t D R : ℝ) : Prop := R ≤ d/t ∧ D ≤ d
-- f is the retained fraction according to Parameters and Fig. 6a.
-- x is the dose tagged as FLASH, y the remaining dose.
def displayed (f x y : ℝ) := y + (1-f)*x
def weighted (f x y : ℝ) := y + f*x
def reduction (f x y : ℝ) := 1 - weighted f x y/(x+y)

theorem nonvacuous : triggered 5 (1/8) 5 40 ∧ weighted (67/100) 5 0 = 67/20 := by
  norm_num [triggered, weighted]

end

end BioProblems.Statements.FlashDoseWeight
