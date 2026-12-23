import Mathlib

namespace BioProblems.Statements.CaudalMonotoneLevels

/- PMC8448308 · Statistical analysis, Table 2 and Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8448308/ -/
noncomputable def loss (a b c d : ℝ) (x y z t : ℝ) (p q r s : ℝ) : ℝ :=
  a*(x-p)^2 + b*(y-q)^2 + c*(z-r)^2 + d*(t-s)^2

def rising (p q r s : ℝ) : Prop := p ≤ q ∧ q ≤ r ∧ r ≤ s

def lastPiece (p u x : ℝ) : Prop :=
  35/100 ≤ x ∧ x ≤ 40/100 ∧ (x-35/100)*(1-p) = (u-p)/20

theorem nonvacuous : ∃ x : ℝ, lastPiece (17/19) (9/10) x :=
  ⟨141/400,by norm_num [lastPiece]⟩

end BioProblems.Statements.CaudalMonotoneLevels
