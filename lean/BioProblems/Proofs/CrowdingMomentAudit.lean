import BioProblems.Statements.CrowdingMomentAudit
open BioProblems.Statements.CrowdingMomentAudit

namespace BioProblems.Proofs.CrowdingMomentAudit

/- PMC12806026 · Fig. 1, Eqs. (1)–(2), (10)–(11), first moments · https://pmc.ncbi.nlm.nih.gov/articles/PMC12806026/ -/
theorem solution_column (c n S : ℝ) :
    good c S - bad c n S = (n-1)*c*S := by
  unfold bad good
  ring

theorem solution_counter :
    good 1 1 - bad 1 3 1 = 2 ∧ good 1 1 - bad 1 4 1 = 3 := by norm_num [bad,good]

theorem solution_match (c x y z : ℝ) :
    c*x*(x+y+z-1)+c*y*(x+y+z-1)+c*z*(x+y+z-1)=good c (x+y+z) := by
  unfold good
  ring

theorem solution_match_four (c x y z w : ℝ) :
    c*x*(x+y+z+w-1)+c*y*(x+y+z+w-1)+c*z*(x+y+z+w-1)+c*w*(x+y+z+w-1)
    =good c (x+y+z+w) := by
  unfold good
  ring

theorem solution_mean (c m v : ℝ) (hc : 0 < c) :
    -c*(v+m^2-m) = -c*m^2 ↔ v=m := by
  constructor
  · intro h
    apply mul_left_cancel₀ hc.ne'
    linarith
  · intro h
    rw [h]
    ring

theorem solution_mixture : ((0:ℝ)+2)/2 = 1 ∧
    (0*(0-1)+2*(2-1):ℝ)/2 ≠ 1*(1-1) := by norm_num

end BioProblems.Proofs.CrowdingMomentAudit
