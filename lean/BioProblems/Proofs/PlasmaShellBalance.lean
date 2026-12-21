import BioProblems.Statements.PlasmaShellBalance
open BioProblems.Statements.PlasmaShellBalance

namespace BioProblems.Proofs.PlasmaShellBalance

/- PMC7542472, Methods Eqs 4, 8–15, Table 2 and shell recursion before Eq 9 · https://doi.org/10.1038/s41598-020-73866-8 -/
theorem solution_core (s d : ℝ) (hd : 0 < d) :
    annulus s d 1 ≠ (s+d)^2 ∧ annulus s d 1+d^2=(s+d)^2 := by
  unfold annulus
  constructor
  · intro h; nlinarith [sq_pos_of_pos hd]
  · ring

theorem solution_recurrence (s d i : ℝ) :
    annulus s d i = (i*s+d)^2-((i-1)*s+d)^2 ∧
    annulus s d i *((2*i-3)*s+2*d) = annulus s d (i-1)*((2*i-1)*s+2*d) := by
  unfold annulus
  constructor <;> ring

theorem solution_inverse (q r u v h k t : ℝ) (ht : 0 < t) :
    r=(1-k*t)*q+t*(u+v+h) ↔ (r-q)/t + k*q-h=u+v := by
  rw [show (r-q)/t+k*q-h=u+v ↔ (r-q)/t=u+v-k*q+h by constructor <;> intro <;> linarith,
    div_eq_iff ht.ne']
  constructor <;> intro <;> nlinarith

theorem solution_unique (a b c d x y u v : ℝ)
    (h : a*d-b*c ≠ 0) (h₁ : a*x+b*y=a*u+b*v) (h₂ : c*x+d*y=c*u+d*v) :
    x=u ∧ y=v := by
  constructor
  · apply mul_left_cancel₀ h
    linear_combination d*h₁-b*h₂
  · apply mul_left_cancel₀ h
    linear_combination a*h₂-c*h₁

end BioProblems.Proofs.PlasmaShellBalance
