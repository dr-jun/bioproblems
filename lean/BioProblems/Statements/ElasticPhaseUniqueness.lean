import Mathlib

namespace BioProblems.Statements.ElasticPhaseUniqueness

/- Lima, defn:U, defn:S, w:1–4 and Continuous dependence (cts), A1–A5, B1–B2, C1–C3
   https://arxiv.org/src/1912.01945 -/

noncomputable def dualEnergy (x β y : ℝ) := x + β*y

theorem nonvacuous : dualEnergy 1 0 2 = 1 ∧ dualEnergy 1 3 2 = 7 := by
  norm_num [dualEnergy]

end BioProblems.Statements.ElasticPhaseUniqueness
