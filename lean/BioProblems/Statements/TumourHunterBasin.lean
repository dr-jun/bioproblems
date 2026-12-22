import Mathlib

namespace BioProblems.Statements.TumourHunterBasin

/- PMC4897590, equations (1)–(24), Theorems 1–5, especially Theorem 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4897590/ -/
def stationary (t h r : ℝ) : Prop :=
  0 < t ∧ 0 < h ∧ 0 < r ∧
  1+t*(1-t)-t*h=0 ∧ h*(r-1/4-t/2)=0 ∧ r*(8*(1-r)-h-5/2+3*t/(t+1))=0
theorem nonvacuous : stationary (1/2) (5/2) (1/2) := by norm_num [stationary]

end BioProblems.Statements.TumourHunterBasin
