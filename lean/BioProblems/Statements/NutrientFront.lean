import Mathlib

namespace BioProblems.Statements.NutrientFront

/- arXiv:2210.01359 · TW and radial evolution theorems, F1–F4, Remarks 5.2–5.3, Corollary Radial · https://arxiv.org/src/2210.01359 -/
def margin (s L M : ℝ) := s^2*M-L

def split (f : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ f r = 0 ∧ (∀ x, 0 < x → x < r → f x < 0) ∧ ∀ x, r < x → 0 < f x

theorem nonvacuous : split (fun x => x-1) 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> intros <;> linarith

end BioProblems.Statements.NutrientFront
