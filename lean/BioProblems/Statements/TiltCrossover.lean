import Mathlib

namespace BioProblems.Statements.TiltCrossover

/- PMC13167261 · Methods, up-down and Statistical Analysis, Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13167261/ -/
/-- Scan all adjacent failure-success pairs. Return count and sum in half-steps. -/
def scan (x : ℕ) : List Bool → ℕ × ℕ
  | [] => (0,0)
  | b :: bs =>
    let z := scan (if b then x - 1 else x + 1) bs
    if !b && bs.head? == some true then (z.1 + 1,z.2 + 2*x + 1) else z

def supine : List Bool := [true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, false, true, false, false, false, true, true, false, true, false, true, false, false, false, true, false, true, true, true, false]
def tilt : List Bool := [true, true, true, true, false, false, true, true, false, true, false, false, true, true, true, false, true, true, true, false, false, false, false, true, false, false, true, false, true, true, true, false, false, true, false, false, true, true, false, false]

theorem nonvacuous : ∃ s, scan 1 s = (1, 3) := ⟨[false,true], by decide⟩

end BioProblems.Statements.TiltCrossover
