import Mathlib

namespace BioProblems.Statements.ColistinWindowProjection

/- PMC8217983 · Eqs. (1)–(12), (20)–(23), Table 1, Constraints in drug administration · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217983/ -/
noncomputable def central (u d c x y : ℝ) := u - d*(x-y) - c*x
noncomputable def printed (u d c x y : ℝ) := u - (d-c)*x + d*y
noncomputable def lag (j r w : ℝ) := j + r*w

theorem nonvacuous : ∃ d c x : ℝ, 0 < d ∧ 0 < c ∧ 0 < x ∧ central 0 d c x 0 < 0 :=
  ⟨1, 1, 1, by norm_num [central]⟩

end BioProblems.Statements.ColistinWindowProjection
