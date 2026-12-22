import Mathlib

namespace BioProblems.Statements.CiprofolGrid

/- PMC13330203 · Dose allocation, Statistical analysis, Fig. 2 and Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13330203/ -/
/-- Scan all adjacent failure-success pairs. Return count and sum in half-steps. -/
def scan (x : ℕ) : List Bool → ℕ × ℕ
  | [] => (0,0)
  | b :: bs =>
    let z := scan (if b then x - 1 else x + 1) bs
    if !b && bs.head? == some true then (z.1 + 1,z.2 + 2*x + 1) else z

def trial : List Bool := [true, true, false, false, false, false, true, true, true, true, false, false, true, false, false, true, false, false, false, true, true, true, false, false, true, true, true, false, true, true, false, true]

theorem nonvacuous : ∃ s, scan 1 s = (1, 3) := ⟨[false,true], by decide⟩

end BioProblems.Statements.CiprofolGrid
