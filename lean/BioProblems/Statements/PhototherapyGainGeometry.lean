import Mathlib

namespace BioProblems.Statements.PhototherapyGainGeometry

/- PMC9999042 · Sections 2.2–3, Eqs. 9–20 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9999042/ -/
noncomputable def photo (i t : ℝ) := -i^2+40*i-14*t^2+170*t+2*i*t-392
noncomputable def heat (i t : ℝ) := -3*i^2+200*i-6*t^2+180*t+30*i*t-1400
theorem nonvacuous : ∃ i t : ℝ, 0 < i ∧ 0 < t ∧ 0 < photo i t ∧ 0 < heat i t := by
  exact ⟨15,4,by norm_num [photo,heat]⟩

end BioProblems.Statements.PhototherapyGainGeometry
