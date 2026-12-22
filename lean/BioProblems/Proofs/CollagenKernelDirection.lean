import BioProblems.Statements.CollagenKernelDirection

namespace BioProblems.Proofs.CollagenKernelDirection

/- PMC11442770 · Methods Eqs. (1)–(7),(12)–(14), Fig. 4 and collagen migration · https://pmc.ncbi.nlm.nih.gov/articles/PMC11442770/ -/
open BioProblems.Statements.CollagenKernelDirection

theorem solution_wrong_support : 1-step (2-1) = 0 ∧ 1-step (2-3) = 1 := by
  norm_num [step]

theorem solution_correct_support (R r : ℝ) : disk R r = 1 ↔ 0 < r ∧ r ≤ R := by
  by_cases hr : 0 < r <;> by_cases h : r ≤ R <;> simp [disk,step,sub_nonneg,hr,h]

theorem solution_square (g u L C b v : ℝ) :
    4*growth g u L C b v =
      u*(g*(C-L)^2-4*b*v-g*(2*u-L-C)^2) := by unfold growth; ring

theorem solution_exclusion (g u L C b v : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (h : g*(C-L)^2 ≤ 4*b*v) : growth g u L C b v ≤ 0 := by
  have hn : g*(C-L)^2-4*b*v-g*(2*u-L-C)^2 ≤ 0 := by
    linarith [mul_nonneg hg (sq_nonneg (2*u-L-C))]
  linarith [solution_square g u L C b v,mul_nonpos_of_nonneg_of_nonpos hu hn]

theorem solution_immune (g b u v d : ℝ) (hv : 0 < v) :
    0 < g*(b*u*v)-d*v ↔ d < g*b*u := by
  rw [show g*(b*u*v)-d*v=(g*b*u-d)*v by ring, mul_pos_iff_of_pos_right hv, sub_pos]

theorem solution_opposite (d j : ℝ) : (1-d)*j+(1-d)*(-j)=0 := by ring

theorem solution_not_reciprocal : 1-(1/2:ℝ) ≠ 1/(1/2) := by norm_num

end BioProblems.Proofs.CollagenKernelDirection
