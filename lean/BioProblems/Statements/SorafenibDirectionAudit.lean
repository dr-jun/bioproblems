import Mathlib

namespace BioProblems.Statements.SorafenibDirectionAudit

/- PMC7011964 · Table 1, Papp, metabolic stability and intrinsic clearance · https://pmc.ncbi.nlm.nih.gov/articles/PMC7011964/ -/
noncomputable def elimination (v t : ℝ) : ℝ := v * 0.693 / t
noncomputable def efflux (back forward : ℝ) : ℝ := back / forward
theorem nonvacuous : 0 < elimination 2000 26.8 ∧ 0 < efflux 1.71 7.13 := by
  norm_num [elimination, efflux]

end BioProblems.Statements.SorafenibDirectionAudit
