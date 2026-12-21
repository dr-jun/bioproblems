import Mathlib

namespace BioProblems.Statements.ColonTreeTail

/- PMC3145618 · Methods, Hypergeometric tests, pgen.1002192.e013 and lineage reconstruction · https://pmc.ncbi.nlm.nih.gov/articles/PMC3145618/ -/
open Finset
def tail (s b n x : ℕ) : ℕ :=
  ∑ ij ∈ antidiagonal n, if x ≤ ij.1 then s.choose ij.1 * b.choose ij.2 else 0
theorem nonvacuous : tail 2 2 2 1 = 5 := by decide

end BioProblems.Statements.ColonTreeTail
