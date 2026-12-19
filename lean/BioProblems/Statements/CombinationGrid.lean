import Mathlib

/- Methods Eqs. (1)–(3), Steps 1–5 and Additional file 1 Markov chain based algorithm, num_smpPer and interior branches.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8456646.1/PMC8456646.1.xml -/
namespace BioProblems.Statements.CombinationGrid
noncomputable section

def peak {ι : Type} [DecidableEq ι] (i j : ι) : ℝ := if j=i then 1 else 0
def best {ι : Type} (f : ι → ℝ) (i : ι) := ∀ j, f j ≤ f i
def change (a b : ℝ) := (a-b)/4
theorem nonvacuous : best (peak (3:ℕ)) 3 ∧ ¬best (peak (3:ℕ)) 1 := by
  constructor
  · intro j; unfold peak; split <;> norm_num
  · intro h; specialize h 3; norm_num [peak] at h

end
end BioProblems.Statements.CombinationGrid
