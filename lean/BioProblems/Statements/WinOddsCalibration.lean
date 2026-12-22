import Mathlib

namespace BioProblems.Statements.WinOddsCalibration

/- 2511.14292 · §2, CPI, EstEqPIM, NuStand, NuAug, §2 inference · https://arxiv.org/abs/2511.14292 -/
noncomputable def odds (p : ℝ) := p/(1-p)
noncomputable def augmented (observed allPairs crossPairs : ℝ) :=
  observed+allPairs-crossPairs

theorem nonvacuous : odds (1/2)=1 ∧ augmented (3/4) (2/3) (3/4)=2/3 := by
  norm_num [odds,augmented]

end BioProblems.Statements.WinOddsCalibration
