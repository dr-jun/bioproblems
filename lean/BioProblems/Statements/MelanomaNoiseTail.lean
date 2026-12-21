import Mathlib

namespace BioProblems.Statements.MelanomaNoiseTail

/- eqn: rhat, eqn: phat, eqn: pi, eqn: <r^2>, eqn: L1, phenotype effective and gaussian · https://arxiv.org/abs/2607.11820 -/
def drift (g p x u : ℝ) := g*(p-x)*u
theorem nonvacuous : drift 1 2 1 1=1 := by norm_num [drift]

end BioProblems.Statements.MelanomaNoiseTail
