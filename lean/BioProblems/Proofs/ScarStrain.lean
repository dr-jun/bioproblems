import BioProblems.Statements.ScarStrain

namespace BioProblems.Proofs.ScarStrain
open BioProblems.Statements.ScarStrain

theorem solution_interior (a b x y z w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    scarRate a b (x-a*y+a^2*z-a^3*w) x (x+b*y+b^2*z+b^3*w) = y + a*b*w := by
  unfold scarRate
  have := add_pos ha hb
  field_simp
  ring

theorem solution_edge (h x y z : ℝ) (hh : h ≠ 0) :
    (x+h*y+h^2*z-x)/h=y+h*z := by field_simp; ring

theorem solution_sum_of_squares (x y z w u v : ℝ) :
    (u*x^2+v*z^2)*(u*y^2+v*w^2)-(u*x*y+v*z*w)^2 = u*v*(x*w-y*z)^2 := by ring

theorem solution_unique (a b c d p q u v : ℝ) (h : a*d-b*c ≠ 0)
    (g : a*p+b*q=a*u+b*v) (k : c*p+d*q=c*u+d*v) : p=u ∧ q=v := by
  constructor
  · apply mul_left_cancel₀ h
    linear_combination d*g-b*k
  · apply mul_left_cancel₀ h
    linear_combination a*k-c*g

theorem solution_strain_order (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x^2-1)/2 < (y^2-1)/2 ↔ x < y := by
  constructor <;> intro h <;> nlinarith

theorem solution_length_order (x y l u : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : l ≤ u) :
    (∀ a b : ℝ, l ≤ a → a ≤ u → l ≤ b → b ≤ u → a*x < b*y) ↔ u*x < l*y := by
  refine ⟨fun h => h u l hu le_rfl le_rfl hu,?_⟩
  intro h a b _ ha hb _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha hx.le)
    (lt_of_lt_of_le h (mul_le_mul_of_nonneg_right hb hy.le))

end BioProblems.Proofs.ScarStrain
