import Mathlib

namespace BioProblems.Statements.StellateInputMemory

/- PMC3852214 · State transition rules for ordinary, inhibited and activation-only nodes · https://pmc.ncbi.nlm.nih.gov/articles/PMC3852214/ -/
def state (x : ℕ) (d : ℤ) := if d ≥ 2 then 2 else if d = 1 then 1 else if d = 0 then x else 0
def run (x : ℕ) (ds : List ℤ) := ds.foldl state x
def inhibitory (b x : ℕ) : Prop := if 0 < b then x = 0 else x = 1 ∨ x = 2

theorem nonvacuous : inhibitory 0 1 ∧ inhibitory 0 2 := by simp [inhibitory]

end BioProblems.Statements.StellateInputMemory
