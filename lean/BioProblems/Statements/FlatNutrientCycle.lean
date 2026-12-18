import Mathlib

/- LaTeX labels 1.13–1.155, thm:1.1a′, thm:1.1′, thm:1.2 and 1.17
   https://arxiv.org/src/2109.14291 -/
namespace BioProblems.Statements.FlatNutrientCycle
noncomputable section

def velocity (μ p s r : ℝ) := μ*(p*Real.tanh r - s*r)

def strobe (P : ℝ → ℝ) (r : ℝ) : Prop :=
  Continuous P ∧ StrictMonoOn P (Set.Ici 0) ∧ P 0 = 0 ∧ P r = r ∧
  (∀ x : ℝ, 0 < x → x < r → x < P x) ∧ (∀ x : ℝ, r < x → P x < x)

theorem nonvacuous : strobe (fun x => x/2) 0 := by
  refine ⟨by fun_prop, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro x _ y _ h
    linarith
  · intro x hx h
    linarith
  · intro x h
    linarith

end
end BioProblems.Statements.FlatNutrientCycle
