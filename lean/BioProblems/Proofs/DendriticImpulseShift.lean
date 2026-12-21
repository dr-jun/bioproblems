import BioProblems.Statements.DendriticImpulseShift
open BioProblems.Statements.DendriticImpulseShift

namespace BioProblems.Proofs.DendriticImpulseShift

/- PMC5585610 · Eqs. 1–13, Algorithms 1–2 and switching times · https://pmc.ncbi.nlm.nih.gov/articles/PMC5585610/ -/
theorem solution_terminal :
    (0:ℝ) ≠ jumpD 2 (1/2) 3 ∧ jumpD 2 (1/2) 3 ≠ jumpD 2 1 3 := by
  norm_num [jumpD]

theorem solution_jump (m d e v : ℝ) :
    -m*d-(-m*(d+e*v))=jumpD m e v := by unfold jumpD; ring

theorem solution_projection (gT gH gI gD h i m e v : ℝ) :
    gT*0+gH*(-h*e*v)+gI*(-i*e*v)+gD*jumpD m e v =
      e*v*(m*gD-h*gH-i*gI) := by unfold jumpD; ring

theorem solution_strict (a b c d r : ℝ) (hab : a ≤ b) (hcd : c < d)
    (hr : 0 < r) (hu : r ≤ 1) :
    (1-r)*a+r*c < (1-r)*b+r*d :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab (by linarith))
    (mul_lt_mul_of_pos_left hcd hr)

theorem solution_local (d c h k v e m r i : ℝ) :
    (r*d*h*(1-h/k)-r*(d+e*v)*h*(1-h/k) = -r*h*(1-h/k)*e*v) ∧
    (-m*c*d-(-m*c*(d+e*v))=jumpD (m*c) e v) ∧
    i*d*h-i*(d+e*v)*h= -i*h*e*v := by
  unfold jumpD
  exact ⟨by ring,by ring,by ring⟩

end BioProblems.Proofs.DendriticImpulseShift
