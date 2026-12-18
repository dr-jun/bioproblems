import Mathlib

namespace BioProblems.Statements.TumorNullclineDulac

noncomputable section

/-! d'Onofrio, arXiv:1309.3337, autonomous system (θ=0), source labels
ncC, ncI, charpol, lascond and dulacth. C already includes α.
a = x φ(x), p = Ψ(x), c and i are the two slopes at a positive intersection. -/

def jac (a p c i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a*c,-a; p*i,-p]
def TargetSlopes : Prop :=
  ∀ a p c i : ℝ, 0 < a → 0 < p →
  (∀ l : ℝ, (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jac a p c i).det =
    l^2 + (p-a*c)*l + p*a*(i-c)) ∧
  ((0 < p-a*c ∧ 0 < p*a*(i-c)) ↔ (c < p/a ∧ c < i))

/-- Weighted vector field after cancelling factors in the positive quadrant. -/
def wx (C : ℝ → ℝ) (y t : ℝ) := C t / y - 1
def wy (a p s q t : ℝ) := -p/a + s*q/a / t
def divB (a s q c y : ℝ) := c/y - s*q/(a*y^2)
def printed (α a s q c y : ℝ) := α*c/y - s*q/(a*y^2)

def TargetDulac : Prop :=
  ∀ (C : ℝ → ℝ) (x y a p s q c α : ℝ), 0 < a → 0 < y → 0 < s →
    0 ≤ q → c ≤ 0 → HasDerivAt C c x →
    deriv (wx C y) x + deriv (wy a p s q) y = divB a s q c y ∧
    (divB a s q c y < 0 ↔ c < 0 ∨ 0 < q) ∧
    (printed α a s q c y = divB a s q c y ↔ α = 1 ∨ c = 0)

theorem nonvacuous :
    HasDerivAt (fun x : ℝ => 2*(1-x/2)) (-1) 1 ∧
    0 < (jac 1 1 (-1) 0).det := by
  constructor
  · convert! (((hasDerivAt_id' (1 : ℝ)).div_const 2).const_sub 1).const_mul 2 using 1
    norm_num
  · norm_num [jac, Matrix.det_fin_two]

end

end BioProblems.Statements.TumorNullclineDulac
