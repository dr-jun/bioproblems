import Mathlib

namespace BioProblems.Statements.AcidWaveFluxCone

/- H₁, eq:tw-system, eq:tw-bc, thm:main, thm:pro, defeta and prop:asymptotic-estimates
   https://arxiv.org/src/2607.13944 -/

noncomputable def fluxRhs (r d c v q : ℝ) := r*(1-v)-q*(c-q)/d

theorem nonvacuous : ∃ r d c v : ℝ, 0<r ∧ 0<d ∧ 0<c ∧ c^2=4*r*d ∧ 0<v ∧ v<1 := by
  exact ⟨1,1,2,1/2,by norm_num⟩

end BioProblems.Statements.AcidWaveFluxCone
