import Mathlib

namespace BioProblems.Statements.MuscleCloneSpatialLaw

noncomputable section

/- PMC5945549, XML FD1–3 and FD5. k indexes n=k+2 cells. z is expected Poisson count in a disk. -/
def cloneMass (k : ℕ) (r t : ℝ) :=
  ((k:ℝ)+1)*Real.exp (-r*t)^2*(1-Real.exp (-r*t))^k
def cdfPrinted (z : ℝ) := 1-Real.exp z
def cdfFixed (z : ℝ) := 1-Real.exp (-z)

theorem nonvacuous : cloneMass 0 1 0 = 1 ∧ cloneMass 1 1 0 = 0 ∧ cdfFixed 0 = 0 := by
  norm_num [cloneMass, cdfFixed]

end

end BioProblems.Statements.MuscleCloneSpatialLaw
