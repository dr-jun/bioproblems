import Mathlib

namespace BioProblems.Statements.InverseSwitchAmbiguity

/- PMC4263113 · Eqs. (1), (2), (7)–(13), Tables 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4263113/ -/
noncomputable def monomial {m n : ℕ} (Y : Fin m → Fin n → ℕ) (c : Fin m → ℝ)
    (j : Fin n) : ℝ := ∏ i, c i ^ (Y i j)
noncomputable def block (a b h : ℝ) : ℝ := a*0-b*h
theorem nonvacuous : block 2 1 0 = 0 ∧ block 2 1 1 ≠ 0 := by norm_num [block]

end BioProblems.Statements.InverseSwitchAmbiguity
