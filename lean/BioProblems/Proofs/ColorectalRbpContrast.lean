import BioProblems.Statements.ColorectalRbpContrast
open BioProblems.Statements.ColorectalRbpContrast

namespace BioProblems.Proofs.ColorectalRbpContrast

/- PMC8029696 · Risk score equation, Table 1, Fig. 5 and validation cohort · https://pmc.ncbi.nlm.nih.gov/articles/PMC8029696/ -/
theorem solution_threshold (a b c d e f g h i m : ℝ) :
    m < risk a b c d e f g h i ↔
    (10000*m - 2943*a - 4835*b - 3609*c + 1757*d + 3660*e + 4157*f -
      4375*h - 1639*i)/5460 < g := by
  unfold risk
  constructor <;> intro he <;> linarith

theorem solution_fiber (a b c d e f g h i t : ℝ) :
    risk (a+1757*t) b c (d+2943*t) e f g h i = risk a b c d e f g h i := by
  unfold risk
  ring

theorem solution_robust (score m err r : ℝ) (h : |err| ≤ r) (hs : m+r < score) :
    m < score + err := by
  linarith [(abs_le.mp h).1]

theorem solution_ambiguity (score m r : ℝ) (h : |score-m| ≤ r) :
    ∃ err : ℝ, |err| ≤ r ∧ score+err = m := by
  exact ⟨m-score, by rwa [abs_sub_comm], by ring⟩

end BioProblems.Proofs.ColorectalRbpContrast
