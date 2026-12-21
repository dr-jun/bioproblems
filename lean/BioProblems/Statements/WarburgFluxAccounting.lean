import Mathlib

namespace BioProblems.Statements.WarburgFluxAccounting

/- arXiv:2404.18613, Mathematical framework labels 20–33 and Fig 7 · https://arxiv.org/abs/2404.18613 -/
def Balance (h g l i b t n z v w u e : ℝ) : Prop :=
  h=g+e ∧ 2*g=l+i ∧ i=b ∧ b=t ∧ 2*g=l+n ∧ b+3*t+n=z ∧ t=v ∧
  2*w=z+v ∧ u= -h+3*g+t+(5/2)*z+(3/2)*v

theorem nonvacuous : Balance 2 1 1 1 1 1 1 5 1 3 16 1 := by norm_num [Balance]

end BioProblems.Statements.WarburgFluxAccounting
