import BioProblems.Statements.CrosstalkBlissOrientation
open BioProblems.Statements.CrosstalkBlissOrientation

namespace BioProblems.Proofs.CrosstalkBlissOrientation

/- PMC5325420 · Eqs. (1)–(5), Fig. 6B–C, Materials and Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC5325420/ -/
theorem solution_printed : bliss (1/2-1) (1/2-1) (1/4-1)=1/2 ∧
    bliss (1-1/2) (1-1/2) (1-1/4)=0 := by norm_num [bliss]
theorem solution_correct (x y z : ℝ) :
    bliss (1-x) (1-y) (1-z)=x*y-z ∧
    bliss (x-1) (y-1) (x*y-1)=2*(1-x)*(1-y) := by
  unfold bliss
  constructor <;> ring
theorem solution_sign (x y z : ℝ) :
    (0 < bliss (1-x) (1-y) (1-z) ↔ z < x*y) ∧
    (bliss (1-x) (1-y) (1-z) < 0 ↔ x*y < z) := by
  rw [(solution_correct x y z).1]
  exact ⟨sub_pos,sub_neg⟩
theorem solution_relative (a b c d : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 < (a-b)/a - (c-d)/c ↔ b*c < a*d := by
  rw [sub_pos,div_lt_div_iff₀ hc ha]
  constructor <;> intro h <;> linarith
theorem solution_boundary :
    drive (2/5) 0 1 1 (4/5)+drive (-1) 0 1 1 (4/5) = -1/3 := by norm_num [drive]
theorem solution_direct (v x y g h k : ℝ) (hg : 0 < g*k+1-x) (hh : 0 < h*k+1-x) :
    drive v x y g k - drive v x y h k =
      v*(1-x)*y*k*(h-g)/((g*k+1-x)*(h*k+1-x)) := by
  unfold drive
  rw [div_sub_div _ _ hg.ne' hh.ne']
  congr 1
  ring

end BioProblems.Proofs.CrosstalkBlissOrientation
