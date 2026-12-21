import BioProblems.Statements.DissolutionSinglePeak
open BioProblems.Statements.DissolutionSinglePeak

namespace BioProblems.Proofs.DissolutionSinglePeak

/- PMC13708321, Eqs. 1–9, intact formulation and model validity §4.1 · https://doi.org/10.3390/pharmaceutics18101334 -/
theorem solution_mass (a b c d z x y w : ℝ) :
    -a*z+(a*z-b*x)+(b*x-c*y+d*w)+(c*y-d*w)=0 := by ring
theorem solution_force (j g x w c d : ℝ) :
    g-c*(j-c*x+d*w)+d*(c*x-d*w)+(c+d)*(j-c*x+d*w) = force g j d := by
  unfold force
  ring
theorem solution_counter (t : ℝ) (ht : 0 ≤ t) :
    (1:ℝ)/2 < 1 ∧ 0 < force (1-t) t 2 := by
  unfold force
  constructor <;> linarith
theorem solution_unique_peak (t : ℝ) (h : 0 < t) :
    (t-t^2/4=0 ↔ t=4) := by
  constructor
  · intro e
    have f : t*(4-t)=0 := by linarith
    linarith [(mul_eq_zero.mp f).resolve_left h.ne']
  · rintro rfl
    norm_num

end BioProblems.Proofs.DissolutionSinglePeak
