import Mathlib

namespace BioProblems.Statements.AntigenShieldBounds

/- PMC9561977 · §2.3 and §§3.1–3.3, Figs. 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9561977/ -/
noncomputable def death (n : ℝ) := (0.225-0.204)*n/(37500+n)+0.204
def feasible (n k m x : ℕ) := x ≤ k ∧ x ≤ m ∧ k + m ≤ n + x

theorem nonvacuous : feasible 10 5 5 0 ∧ feasible 10 5 5 5 := by norm_num [feasible]

end BioProblems.Statements.AntigenShieldBounds
