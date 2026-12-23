import Mathlib

namespace BioProblems.Statements.FormularyTradeoffs

/- PMC7923485 · Methods, MAUT VTO, NR and R (1–2), ACEA VTO and PVTO, Results MCDA and ACEA properties 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7923485/ -/
noncomputable def den (x p : ℝ) := 2/x + p*x
noncomputable def price (x y p : ℝ) := den x 1/den y p

theorem nonvacuous : ∃ x y p : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
    0 < p ∧ p < 1 ∧ 0 < price x y p := ⟨1/2,1/2,1/2,by norm_num [price,den]⟩

end BioProblems.Statements.FormularyTradeoffs
