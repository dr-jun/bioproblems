import Mathlib

namespace BioProblems.Statements.PKFixedDesignFisher

noncomputable section

/-! Shivva et al., PMC3697038, Eqs. (2)–(5), fixed effects only.
v is the variance, not the standard deviation. J contains the design sensitivities.
The polynomial response below is a constructed test of the universal design quantifier. -/
open Filter Topology Matrix

def fisher {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) (v : ℝ) :=
  v⁻¹ • (J.transpose * J)

def TargetScaling : Prop :=
  ∀ {n p : ℕ}, p ≠ 0 → ∀ J : Matrix (Fin n) (Fin p) ℝ,
    (∀ v : ℝ, (fisher J v).det = (v⁻¹)^p * (J.transpose * J).det) ∧
    (Tendsto (fun v => (fisher J v).det) (𝓝[>] 0) atTop ↔
      0 < (J.transpose * J).det)

def basis (t : ℝ) := (t - 1) * (t - 2) * (t - 3)
def response (a b t : ℝ) := a + b * basis t
def design (s t u : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, basis s; 1, basis t; 1, basis u]

def TargetDesign : Prop :=
  (∀ a b c d : ℝ, (∀ t : ℝ, 0 < t → response a b t = response c d t) → a = c ∧ b = d) ∧
  (∀ s t u v : ℝ, (fisher (design s t u) v).det =
    (v⁻¹)^2 * ((basis s - basis t)^2 + (basis s - basis u)^2 + (basis t - basis u)^2)) ∧
  (∀ v : ℝ, 0 < v → (fisher (design 1 2 3) v).det = 0 ∧
    (fisher (design 1 2 4) v).det = 72 / v^2)

theorem nonvacuous :
    response 1 2 1 = response 1 3 1 ∧ response 1 2 4 ≠ response 1 3 4 ∧
    (2 : ℕ) < 3 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 := by
  norm_num [response, basis]

end

end BioProblems.Statements.PKFixedDesignFisher
