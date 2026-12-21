import Mathlib

namespace BioProblems.Statements.AcidFluxSelection

/- Metabolism, Eqs. (0.1)–(0.5), Fig. 1 and treatment simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4421891.1/PMC4421891.1.xml -/

noncomputable def supply (p A o g k : ℝ) := (p*A*g + 27*o*k/5)/(g+k)
noncomputable def proton (p V o h : ℝ) := h*29*(p*V-o)/5

theorem nonvacuous : ∃ p A o g k : ℝ, 1 < p ∧ 0 < A ∧ 0 < o ∧ 0 < g ∧
    0 < k ∧ supply p A o g k = 127/10 := by
  exact ⟨2,10,1,1,1,by norm_num [supply]⟩

end BioProblems.Statements.AcidFluxSelection
