import Mathlib

namespace BioProblems.Statements.ClusterDrugNull

/- arXiv:2209.04364 · Methods, Problem setup, Methods compared, Simulation scenarios, PROUD trial · https://arxiv.org/abs/2209.04364 -/
open Finset

noncomputable def tail {ι : Type} (Ω : Finset ι) (w score : ι → ℝ) (i : ι) :=
  ∑ j ∈ Ω, if score i ≤ score j then w j else 0

theorem nonvacuous : tail (range 3) (fun _ => 1/3) (fun j => (j : ℝ)) 1 = 2/3 := by
  norm_num [tail, sum_range_succ]

end BioProblems.Statements.ClusterDrugNull
