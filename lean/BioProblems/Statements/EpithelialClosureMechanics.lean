import Mathlib

namespace BioProblems.Statements.EpithelialClosureMechanics

/- arXiv:1808.01954 · Vertex model Eq. vm, Fig. 1G and Fig. 4, catch bond model and model implementation · https://arxiv.org/abs/1808.01954 -/
noncomputable def raw (p γ Γ : ℝ) := Γ*p^2+γ*p
noncomputable def off (a b c d f : ℝ) := a*Real.exp (-f/c)+b*Real.exp (-f/d)
theorem nonvacuous : ∃ γ Γ p : ℝ, 0 < Γ ∧ 0 < p ∧ raw p γ Γ < 0 := by
  exact ⟨-2,1,1,by norm_num [raw]⟩

end BioProblems.Statements.EpithelialClosureMechanics
