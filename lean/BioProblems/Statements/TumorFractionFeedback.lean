import Mathlib

namespace BioProblems.Statements.TumorFractionFeedback

/- PMC12392621 · Eqs. (1)–(2), Figs. 3–4, Methods, mathematical modeling · https://pmc.ncbi.nlm.nih.gov/articles/PMC12392621/ -/
noncomputable def driving (a b d w h : ℝ) := d-a/(1-w)+b/(w*(1+h))
theorem nonvacuous : driving 1 1 0 (1/2) 0=0 := by norm_num [driving]

end BioProblems.Statements.TumorFractionFeedback
