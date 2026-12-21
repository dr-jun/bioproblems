import Mathlib

namespace BioProblems.Statements.LineageSwitchCurvature

/- arXiv:2104.04227v1, Intro main theorem, Preliminary results system, At_most_bistability.tex theorem and curvature criterion · https://arxiv.org/abs/2104.04227 -/
open Set
/-- Between two unit-slope points the return map has slope strictly above one.
The paper's strict curvature implies this, including nonhyperbolic cases. -/
def Arch (F : ℝ → ℝ) : Prop :=
  ∀ u x v : ℝ, 0 < u → u < x → x < v →
    deriv F u = 1 → deriv F v = 1 → 1 < deriv F x

def Curve (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Ici 0) ∧ DifferentiableOn ℝ F (Ioi 0) ∧ Arch F

noncomputable def model (x : ℝ) : ℝ := 2 - 1 / (2*(1+x)^2)

theorem nonvacuous : Curve model ∧ model 0 = 3/2 := by
  have h : ∀ x : ℝ, 0 ≤ x → HasDerivAt model (1/(1+x)^3) x := by
    intro x hx
    unfold model
    have h₀ : 2*(1+x)^2 ≠ 0 := by positivity
    have d := (((hasDerivAt_const x (1 : ℝ)).div ((((hasDerivAt_id' x).const_add 1).pow 2).const_mul 2) h₀)).const_sub 2
    have eq : 1/(1+x)^3 = -( (0*(2*(1+x)^2)-1*(2*((2 : ℕ)*(1+x)^(2-1)*1))) / (2*(1+x)^2)^2) := by
      norm_num
      field_simp
    rw [eq]
    exact d
  refine ⟨⟨fun x hx => (h x hx).continuousAt.continuousWithinAt,
    fun x hx => (h x (le_of_lt hx)).differentiableAt.differentiableWithinAt, ?_⟩, by norm_num [model]⟩
  intro u x v hu _ _ e _
  exfalso
  have a : 1 < (1+u)^3 := one_lt_pow₀ (by linarith) (by decide)
  rw [(h u hu.le).deriv] at e
  exact (div_lt_self (by norm_num : (0 : ℝ) < 1) a).ne e

end BioProblems.Statements.LineageSwitchCurvature
