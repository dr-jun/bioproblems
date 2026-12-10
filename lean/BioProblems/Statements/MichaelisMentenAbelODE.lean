import Mathlib

/-! # First order ODE from Michaelis–Menten kinetics
https://mathoverflow.net/questions/209609

On a nonsingular interval the reciprocal substitution converts the equation exactly
into an Abel equation of the first kind.
-/
namespace BioProblems.Statements.MichaelisMentenAbelODE

def Target : Prop := ∀ (A₀ A₁ A₂ B l r : ℝ) (x : ℝ → ℝ), l < r →
    (∀ y ∈ Set.Ioo l r, x y ≠ 0) →
    ((∀ y ∈ Set.Ioo l r, HasDerivAt x (A₀ + A₁ * x y + A₂ * y + B * y / x y) y) ↔
      (let u := fun y => (x y)⁻¹
       ∀ y ∈ Set.Ioo l r, HasDerivAt u
         (-(A₁ * u y) - (A₀ + A₂ * y) * (u y)^2 - B * y * (u y)^3) y)) 

theorem nonvacuous : ∃ (l r : ℝ) (x : ℝ → ℝ), l < r ∧ ∀ y ∈ Set.Ioo l r, x y ≠ 0 :=
  ⟨0, 1, fun _ => 1, by norm_num, fun _ _ => one_ne_zero⟩

end BioProblems.Statements.MichaelisMentenAbelODE
