import Mathlib

namespace BioProblems.Statements.WntTimescaleWindow

/- PMC12823063 · Fig. 4, Fig. 5, Appendix 3 (21)–(41), main (3)–(10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12823063/ -/
noncomputable def fast (r d p q : ℝ) := 1+r*d*p/(d*p+(1-d)*q)
noncomputable def middle (r d : ℝ) := (1+r)/(1+r*(1-d))
noncomputable def hill (h x : ℝ) := x^2/(x^2+h^2)

theorem nonvacuous : fast 1 (1/2) 1 1 = 3/2 ∧ middle 1 (1/2)=4/3 ∧
    hill 1 (middle 1 (1/2)-1) < hill 1 (fast 1 (1/2) 1 1-1) ∧
    hill 1 (middle 1 (1/2)-1) < 1/2*hill 1 1 := by norm_num [fast,middle,hill]

end BioProblems.Statements.WntTimescaleWindow
