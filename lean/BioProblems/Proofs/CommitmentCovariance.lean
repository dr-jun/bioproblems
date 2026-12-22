import BioProblems.Statements.CommitmentCovariance

noncomputable section
namespace BioProblems.Proofs.CommitmentCovariance
open BioProblems.Statements.CommitmentCovariance

theorem solution_nonsymmetric : printed (-1) 1 0 (-1) 1 0 1 = -2 := by norm_num [printed]
theorem solution_exception (a b c d x y z : ℝ) (hx : 0 < x+z) :
    printed a b c d x y z=0 ↔ c=b := by
  have h : printed a b c d x y z=(c-b)*(x+z) := by unfold printed; ring
  rw [h,mul_eq_zero, or_iff_left hx.ne', sub_eq_zero]
theorem solution_repaired (a b c d x y z v : ℝ) :
    x*c+y*d+a*y+b*z+2*v=y*a+z*b+c*x+d*y+2*v := by ring
theorem solution_stationary (x y z : ℝ) (h₁ : -2*x+2*y+2=0)
    (h₂ : -2*y+z=0) (h₃ : -2*z+2=0) :
    x=3/2 ∧ y=1/2 ∧ z=1 ∧ 0 < x*z-y^2 := by
  have hx : x=3/2 := by linarith
  have hy : y=1/2 := by linarith
  have hz : z=1 := by linarith
  exact ⟨hx,hy,hz,by rw [hx,hy,hz]; norm_num⟩
theorem solution_hill (x : ℝ) (hx : 0 ≤ x) : x/(1+x)+1/(1+x)=1 := by
  have h : 0 < 1+x := by linarith
  field_simp
  ring

end BioProblems.Proofs.CommitmentCovariance
