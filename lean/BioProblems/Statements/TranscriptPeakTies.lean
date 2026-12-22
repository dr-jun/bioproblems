import Mathlib

namespace BioProblems.Statements.TranscriptPeakTies

/- PMC9762028 · Methods, circular three- and five-sample peak rules and ranking thresholds · https://pmc.ncbi.nlm.nih.gov/articles/PMC9762028/ -/
def windows (xs : List ℕ) (d : ℕ) : List ℕ :=
  (List.range xs.length).map fun i =>
    ((xs ++ xs).drop i |>.take d).sum
def accept (mid total rank bound : ℕ) : Prop := bound < rank ∧ 3*total < 10*mid
theorem nonvacuous : accept 11 34 19 18 := by norm_num [accept]

end BioProblems.Statements.TranscriptPeakTies
