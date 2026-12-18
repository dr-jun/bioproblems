import Mathlib

/- 10.1111/risa.12684 • §§2.1–2.2 Eq (6), Definition 1, §3.3 Conjecture 1 and §3.1 (11)–(12)
   All fixed n≥3. Exact survival, all-ones initial condition, constant rates, generic structural identifiability against all admissible alternatives. Exact list of 3n−3 and completeness. Audit the two-stage displays separately. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Statements.MSCEChainIdentification
noncomputable section

def stage (a b u x y : ℝ) : ℝ := a*x^2 - (a+b+u)*x + b + u*x*y
def last (a b u z : ℝ) : ℝ := u + (a-b-u)*z - a*z^2
def fibre (a b u v : ℝ) : ℝ × ℝ × ℝ := (u*v, a*u, a-b-u)

/-- Equality of coefficient rows after the Laurent comparison. S is the slope,
P the residue at the penultimate variable, R its linear coefficient. -/
structure Rows (a b u v c d A B U V C D S P R L : ℝ) : Prop where
  slope : v = V*S
  square : a = A*S
  pole : -v*P = 2*A*S*P
  linear : v*R = 2*A*S*R
  residue : V*L*P = L*d - D
  response : L*c - C*L^2 = V*L*R
  quadratic : R*c = A*R^2
  atInitial : P = 0 → d = D
  terminal : R = 0 → P = 0 → ∀ w, S * last a b u w = last A B U (S*w)

theorem nonvacuous :
    (Rows 4 5 1 2 1 2 2 2 2 1 1 2 2 0 0 1 ∧
     fibre 4 5 1 2 = fibre 2 2 2 1) := by
  constructor
  · constructor <;> norm_num [last]
    intro w
    ring
  · norm_num [fibre]

end
end BioProblems.Statements.MSCEChainIdentification
