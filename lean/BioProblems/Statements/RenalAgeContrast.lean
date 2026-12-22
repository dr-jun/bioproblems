import Mathlib

namespace BioProblems.Statements.RenalAgeContrast

/- PMC11429240 · Methods GFR, Assessment criteria, Tables 2–4, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11429240/ -/
noncomputable def gfr (age wt cr area sex : ℝ) :=
  (140-age)*wt/(72*(cr/88.42))* (1.73/area)*sex
theorem nonvacuous : ∃ w c b : ℝ, 0 < w ∧ 0 < c ∧ 0 < b ∧
    0 < gfr 70 w c b 0.82 := ⟨70,88.42,1.73,by norm_num [gfr]⟩

end BioProblems.Statements.RenalAgeContrast
