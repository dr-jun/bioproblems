import Mathlib

/- TrackBNine · Eq. 8, Thms 3.1–3.2, Algorithm 1 and Thms 4.1–4.3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13087137.1/PMC13087137.1.xml -/
namespace BioProblems.Statements.VascularRay
noncomputable section

def volume (t : ℝ) := Real.exp t
def capacity (t : ℝ) := 2 * volume t
def growth (v k : ℝ) := 2 / Real.log 2 * v * Real.log (k/v) - v
def squareGain (x y : ℝ) := (1 + x + (x^2-y^2)/2)^2 + (y + x*y)^2

theorem nonvacuous : volume 0 = 1 ∧ capacity 0 = 2 ∧ 0 < 2 / Real.log 2 := by
  norm_num [volume, capacity]
  positivity

end
end BioProblems.Statements.VascularRay
