import BioProblems.Statements.EpidermalOrientationMix
open BioProblems.Statements.EpidermalOrientationMix

namespace BioProblems.Proofs.EpidermalOrientationMix

/- PMC13381794 · Eqs. 1–13 and Figs. 2, 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13381794/ -/
theorem solution_contrast (a b c : ℝ) :
    late a b c - early a b c = 2/5*(a-c) := by
  unfold early late
  ring

theorem solution_sign (a b c : ℝ) : early a b c < late a b c ↔ c < a := by
  rw [← sub_pos, solution_contrast, mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2/5),sub_pos]

theorem solution_stages (a b c x y z : ℝ) :
    late x y z - early a b c = (a+x-c-z)/5+
      (early (x-a) (y-b) (z-c)+late (x-a) (y-b) (z-c))/2 := by
  unfold early late
  ring

theorem solution_order_reversal :
    late 3 2 1 < early 7 6 5 ∧ early 3 2 1 < late 3 2 1 := by norm_num [early,late]

end BioProblems.Proofs.EpidermalOrientationMix
