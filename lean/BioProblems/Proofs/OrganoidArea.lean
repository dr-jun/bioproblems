import BioProblems.Statements.OrganoidArea
open BioProblems.Statements.OrganoidArea

namespace BioProblems.Proofs.OrganoidArea

/- eq:energy1, eq:apicobasal_term, eq:redvol and eq:redvol_semianalytical · https://arxiv.org/abs/1910.11919 -/
theorem solution_gap (t : ℝ) (ht : 0 < t) :
    (energy t - 3)*t^2 = (t-1)^2*(2*t+1) := by
  unfold energy
  field_simp
  ring
theorem solution_unique (t : ℝ) (ht : 0 < t) (hne : t ≠ 1) : 3 < energy t := by
  have h : 0 < (energy t - 3)*t^2 := by
    rw [solution_gap t ht]
    have he : t-1 ≠ 0 := sub_ne_zero.mpr hne
    positivity
  exact lt_of_sub_pos (pos_of_mul_pos_left h (sq_nonneg _))
theorem solution_bending (a b c d h : ℝ) :
    a*(1-c*h/2)*(1-d*h/2)+b*(1+c*h/2)*(1+d*h/2) =
    (a+b)*(1+c*d*h^2/4)+(b-a)*(c+d)*h/2 := by ring

end BioProblems.Proofs.OrganoidArea
