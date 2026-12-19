import Mathlib

/- Methods, Calculation of population properties based on strongly connected components, four displays.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5787708.1/PMC5787708.1.xml -/
namespace BioProblems.Statements.PluripotencyFlux
noncomputable section

def total {ι : Type} [Fintype ι] (f : ι → ι → ℝ) (j : ι) := ∑ k, f k j
def keep (n : ℕ) (s : ℝ) : Prop := 10 < n ∧ 7/10 < s
theorem nonvacuous : keep 11 (4/5) ∧ ¬keep 10 1 ∧ ¬keep 12 (7/10) := by
  norm_num [keep]

end
end BioProblems.Statements.PluripotencyFlux
