import BioProblems.Statements.AdalimumabDepotConvolution
open BioProblems.Statements.AdalimumabDepotConvolution

namespace BioProblems.Proofs.AdalimumabDepotConvolution

/- PMC13592724 · Eqs. (1)–(5) and downstream plasma cell equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13592724/ -/
theorem solution_pool (p P Q d A X Y : ℝ) (hp : 0 < p) :
    response p P Q d A=response p X Y d A ↔ P+Q=X+Y := by
  unfold response
  rw [sub_left_inj,mul_right_inj' hp.ne']

theorem solution_source (p P Q d A : ℝ) (hp : 0 < p) :
    (response p P Q d A+d*A)/p = P+Q := by
  unfold response
  field_simp
  ring

theorem solution_kernel (a d x y : ℝ) (hne : a ≠ d) :
    a*(-d*y+a*x)/(a-d)+d*(a*(y-x)/(a-d))=a*x := by field_simp; ring

theorem solution_equal (a t x : ℝ) : a*(x-a*t*x)+a*(a*t*x)=a*x := by ring

theorem solution_time_loss (U I H r : ℝ → ℝ) (t : ℝ)
    (hi : HasDerivAt I (r t) t) (hu : HasDerivAt U (H t - r t * U t) t) :
    HasDerivAt (fun z => Real.exp (I z) * U z) (Real.exp (I t)*H t) t := by
  convert hi.exp.mul hu using 1 <;> first | rfl | ring

end BioProblems.Proofs.AdalimumabDepotConvolution
