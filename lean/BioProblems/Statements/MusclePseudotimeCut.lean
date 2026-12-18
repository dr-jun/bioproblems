import Mathlib

namespace BioProblems.Statements.MusclePseudotimeCut

noncomputable section

/- PMC7225128 · 10.1242/dev.183855
   Change in pseudotime analysis (DEV183855UM1) and Results on lineage regression, Fig. 7A. -/
def change (now next : ℝ) := next - now
def methodsCut (d σ : ℝ) : Prop := d < σ
def resultCut (d σ : ℝ) : Prop := d < -(σ/2)

-- The two increments 1 and -3 have mean -1 and population deviation 2.
theorem nonvacuous : change 3 4 = 1 ∧ change 3 0 = -3 ∧
    (((1:ℝ) + 1)^2 + (-3 + 1)^2)/2 = 2^2 := by
  norm_num [change]

end

end BioProblems.Statements.MusclePseudotimeCut
