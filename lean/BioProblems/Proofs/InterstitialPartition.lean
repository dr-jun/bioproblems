import BioProblems.Statements.InterstitialPartition
open BioProblems.Statements.InterstitialPartition

namespace BioProblems.Proofs.InterstitialPartition

/- PMC13749016 · Eqs. (1)–(3), excluded volume and diffusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC13749016/ -/
theorem solution_consistency (f g r h : ℝ) (hr : 0 < r) (hg : 0 ≤ g) :
    loss f r h * (Real.pi*r^2) = drag g r h * (f*(g+2*r)^2) := by
  unfold loss drag; field_simp
theorem solution_inverse (x y r b : ℝ) (h : x < y) (hb : 0 < b) :
    (y*(b*(r+x))-x*(b*(r+y)))/(b*(r+y)-b*(r+x)) = r := by
  have hp := mul_lt_mul_of_pos_left (add_lt_add_right h r) hb
  apply (div_eq_iff (sub_pos.mpr hp).ne').2
  ring
theorem solution_radius (r x y f : ℝ) (hr : 0 < r) (hf : 0 < f)
    (hx : 0 ≤ x) (hy : x < y) : loss f r x < loss f r y := by
  unfold loss
  apply mul_lt_mul_of_pos_left _ hf
  exact pow_lt_pow_left₀ (by have := div_lt_div_of_pos_right hy hr; linarith) (by positivity) (by norm_num)

end BioProblems.Proofs.InterstitialPartition
