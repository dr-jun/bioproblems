import Mathlib

namespace BioProblems.Statements.EndoscopePools

/- PMC12998894 · Statistical Analysis, Fig. 2, Tables 2 and 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12998894/ -/
/-- Scan all adjacent failure-success pairs. Return count and sum in half-steps. -/
def scan (x : ℕ) : List Bool → ℕ × ℕ
  | [] => (0,0)
  | b :: bs =>
    let z := scan (if b then x - 1 else x + 1) bs
    if !b && bs.head? == some true then (z.1 + 1,z.2 + 2*x + 1) else z

def saline : List Bool := [true, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, true, false, false, false, false, true]
def adjunct : List Bool := [true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, false, true, true, false, false]

theorem nonvacuous : ∃ s, scan 1 s = (1, 3) := ⟨[false,true], by decide⟩

end BioProblems.Statements.EndoscopePools
