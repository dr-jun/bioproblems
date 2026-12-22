import BioProblems.Statements.EndoscopePools
open BioProblems.Statements.EndoscopePools

namespace BioProblems.Proofs.EndoscopePools

/- PMC12998894 · Statistical Analysis, Fig. 2, Tables 2 and 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12998894/ -/
theorem solution_saline : scan 15 saline = (7,255) ∧ saline.length = 30 := by decide

theorem solution_adjunct : scan 15 adjunct = (7,207) ∧ adjunct.length = 30 := by decide

theorem solution_means :
    (255:ℚ)/(20*7) = 51/28 ∧ (207:ℚ)/(20*7) = 207/140 ∧
    (51:ℚ)/28 - 207/140 = 12/35 := by norm_num

theorem solution_three (a b c : ℝ) (h : a ≤ b) (g : b ≤ c) :
    3*(a-1/3)^2+3*(b-1/3)^2+6*(c-1/6)^2 -
      (3*(1/4-1/3)^2+3*(1/4-1/3)^2+6*(1/4-1/6)^2) =
      3*(a-1/4)^2+3*(b-1/4)^2+6*(c-1/4)^2+(c-b)+(b-a)/2 ∧
    0 ≤ (c-b)+(b-a)/2 := by
  constructor
  · ring
  · linarith

theorem solution_two_blocks (a b c d : ℝ) (h : a ≤ b) (g : c ≤ d) :
    5*(a-2/5)^2+10*(b-3/10)^2+9*(c-7/9)^2+3*(d-2/3)^2 =
      5*(a-1/3)^2+10*(b-1/3)^2+9*(c-3/4)^2+3*(d-3/4)^2+
      (b-a)*2/3+(d-c)/2 + (5*(1/3-2/5)^2+10*(1/3-3/10)^2+
      9*(3/4-7/9)^2+3*(3/4-2/3)^2) ∧ 0 ≤ (b-a)*2/3+(d-c)/2 := by
  constructor
  · ring
  · linarith

end BioProblems.Proofs.EndoscopePools
