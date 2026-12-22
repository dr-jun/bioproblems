import Mathlib

namespace BioProblems.Statements.TumourCoverage

/- PMC6497642 · Eqs. (2)–(17), Optimizing injection strategies, Figs. 3–5 -/
def Worst {X : Type*} (f : X → ℝ) (w : ℝ) : Prop :=
  (∃ x, f x = w) ∧ ∀ x, w ≤ f x

def Covers {X : Type*} (f : X → ℝ) (θ m : ℝ) : Prop := ∀ x, θ < m * f x

theorem nonvacuous :
    Worst (fun x : Bool => if x then 2 else 1) 1 ∧
    Covers (fun x : Bool => if x then 2 else 1) 1 2 := by
  refine ⟨⟨⟨false, rfl⟩, ?_⟩, ?_⟩ <;> intro x <;> cases x <;> norm_num

end BioProblems.Statements.TumourCoverage
