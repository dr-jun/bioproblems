import Mathlib

namespace BioProblems.Statements.FollicleColourNull

/- PMC4649262, Fig. 2E and Supplemental Experimental Procedures, Simulation strategy for IFE–PSU color correlation · https://doi.org/10.1016/j.stemcr.2015.09.013 -/
noncomputable def miss (m g : ℝ) := Real.exp (m*(g-1))
theorem nonvacuous : 0 < miss 1 (1/2) ∧ miss 1 (1/2) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

end BioProblems.Statements.FollicleColourNull
