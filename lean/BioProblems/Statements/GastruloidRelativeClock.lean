import Mathlib

namespace BioProblems.Statements.GastruloidRelativeClock

/- PMC13756060 · STAR Methods, Equations 1–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13756060/ -/
noncomputable def move {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  (∑ j, W j i*x j) - ∑ j, W i j*x i

noncomputable def velocity {n : ℕ} (W : Fin n → Fin n → ℝ) (g x : Fin n → ℝ) (i : Fin n) :=
  g i*x i + move W x i

theorem nonvacuous : ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 :=
  ⟨fun _ => 1/2,by norm_num⟩

end BioProblems.Statements.GastruloidRelativeClock
