import Mathlib

namespace BioProblems.Statements.DegenerateFluxShooting

/- df:front, frontdef1–2, main1–2, BC1bis, BC2, Ode2, linSd, asym3
   https://arxiv.org/src/2103.07775 -/

noncomputable def gap (u v d : ℝ) := u+d*v-1
noncomputable def force (u v r : ℝ) := r*(1-u)*v*(1-v)
noncomputable def resonance (d c r μ : ℝ) : Prop :=
  c*μ = d*(1-d) ∧ μ^2+c*μ = d*r

theorem nonvacuous : resonance (1/2) 1 (5/8) (1/4) ∧ gap (3/4) (3/4) (1/2) > 0 := by
  norm_num [resonance, gap]

end BioProblems.Statements.DegenerateFluxShooting
