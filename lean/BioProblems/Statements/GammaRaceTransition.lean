import Mathlib

namespace BioProblems.Statements.GammaRaceTransition

/- arXiv:2402.19045v1 · Constant environment, pext, Fig. 2b, periodic branching equation · https://arxiv.org/abs/2402.19045v1 -/
noncomputable def pg (p h : ℝ) := p+(1-p)*h^2
noncomputable def period (A B C w : ℝ) := A*(B*w+1-B)+C

theorem nonvacuous : ∃ p h : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < h ∧ h < 1 ∧ pg p h = h :=
  ⟨1/3, 1/2, by norm_num [pg]⟩

end BioProblems.Statements.GammaRaceTransition
