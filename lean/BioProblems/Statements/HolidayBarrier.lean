import Mathlib

namespace BioProblems.Statements.HolidayBarrier

/- arXiv:2502.09392v3 · Theorem 1, Eqs 9–19, bioRxiv v3 p. 15 and arXiv v3 final Euler comparison · https://arxiv.org/src/2502.09392v3 -/
open Set
noncomputable section
def sens (l x y u : ℝ) := ((1-x-l*y)*(1-2*u)-1/4)*x
def res (l x y : ℝ) := (3/4-l*x-y)*y
def barrier (a x y s b : ℝ) := x-s-a*(b-y)
def rowA (l a x y s b : ℝ) := x+l*y-5/4+s-a*l*b
def rowD (l a x y s b : ℝ) := 6+a*((1+l)*(x+y)-2)+s*(a-l)-a*b*(l*a-1)
def rowC (l a x y b : ℝ) := 3/4-l*x-y+b*(l*a-1)
def dominates (T : ℝ) (W Z v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∃ f g : ℝ → ℝ, ContinuousOn f (Icc 0 t) ∧ ContinuousOn g (Icc 0 t) ∧
    (∀ r ∈ Icc 0 t, 0 ≤ f r ∧ 0 ≤ g r ∧ f r + g r ≤ 9) ∧
    (∫ r in (0 : ℝ)..t, (f r * W r + g r * Z r)) ≤ v t
theorem nonvacuous :
    sens 1 (1/20) (1/5) 0 > 0 ∧ res 1 (1/20) (1/5) > 0 ∧
    sens 2 (1/20) (1/5) 0 > 0 ∧ res 2 (1/20) (1/5) > 0 ∧
    (1:ℝ)/4 < 1/((1+1/100)*(1+2)) ∧
    (1+1/100)*((1:ℝ)/20+1/5) = 101/400 := by
  norm_num [sens,res]
end

end BioProblems.Statements.HolidayBarrier
