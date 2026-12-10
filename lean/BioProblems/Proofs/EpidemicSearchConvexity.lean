import BioProblems.Statements.EpidemicSearchConvexity
import Mathlib

namespace BioProblems.Proofs.EpidemicSearchConvexity

open BioProblems.Statements.EpidemicSearchConvexity in
theorem solution_disproof : ¬ BioProblems.Statements.EpidemicSearchConvexity.Target := by
  intro h
  let p (k : ℕ) : ℝ := if k = 1 then 1/4 else if k = 2 then 3/4 else 0
  have cv : ConvexOn ℝ (Set.Icc 0 1) (f 2 p 1 1 1 3) := by
    apply h <;> norm_num [p, Finset.sum_range_succ]
    intro k
    split_ifs <;> norm_num
  obtain ⟨_, hc⟩ := cv
  have bad := hc (x := 1/96) (y := 1/24) (a := 1/2) (b := 1/2)
  norm_num [Set.mem_Icc, p, f, f1, g, gd, Finset.sum_range_succ] at bad

end BioProblems.Proofs.EpidemicSearchConvexity
