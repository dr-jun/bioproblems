import BioProblems.Statements.TumorAdhesionCusp
open BioProblems.Statements.TumorAdhesionCusp

namespace BioProblems.Proofs.TumorAdhesionCusp

/- eqs pone, poneA and ptheory, Appendix interaction forces, Fig. nvst · https://arxiv.org/abs/1906.11292 -/
theorem solution_abs_counterexample : |(1:ℝ)-2| ≠ 1-2 := by norm_num
theorem solution_cusp (u v : ℝ) :
    |u-v| = if v ≤ u then u-v else v-u := by
  split
  · exact abs_of_nonneg (by linarith)
  · rw [abs_of_neg (by linarith : u-v<0)]
    ring
theorem solution_gap (G E r s x y : ℝ) (hx : 0<x) (hy : 0<y) (he : G*E=r*s*y^2) :
    pressure G E r s x-pressure G E r s y = r*s*(x-y)^2/x := by
  unfold pressure
  field_simp
  linear_combination (y-x)*he
theorem solution_optimal (G E r s x y : ℝ) (hx : 0<x) (hy : 0<y)
    (he : G*E=r*s*y^2) (hr : 0<r) (hs : 0<s) (hn : x≠y) :
    pressure G E r s y < pressure G E r s x := by
  apply sub_pos.mp
  rw [solution_gap _ _ _ _ _ _ hx hy he]
  have ht := sub_ne_zero.mpr hn
  positivity

end BioProblems.Proofs.TumorAdhesionCusp
