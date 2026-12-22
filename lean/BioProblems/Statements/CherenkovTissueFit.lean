import Mathlib

namespace BioProblems.Statements.CherenkovTissueFit

/- PMC13246582 · Eqs. (2)–(4), Figs. 3, 5, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13246582/ -/
noncomputable def n (a b : ℝ) :=
  0.0044 - 0.0821*a + 0.0052*b + 0.026*a^2 + 0.0618*a*b +
    0.0000826*b^2 + 0.0137*a^3 - 0.0012*a^2*b
noncomputable def d (a b : ℝ) :=
  0.014 + 0.31*a + 0.01*b - 3.0163*a^2 + 0.392*a*b +
    0.000313*b^2 + 3.7495*a^3 + 1.5731*a^2*b
noncomputable def light (a b : ℝ) := n a b / d a b

theorem nonvacuous : ∃ a b : ℝ, 0.01 ≤ a ∧ a ≤ 1 ∧ 2 ≤ b ∧ b ≤ 40 ∧
    0 < light a b := ⟨0.1, 40, by norm_num [light,n,d]⟩

end BioProblems.Statements.CherenkovTissueFit
