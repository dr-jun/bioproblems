import BioProblems.Statements.ItoTumorRotation

open BioProblems.Statements.ItoTumorRotation

/- LaTeX labels 3–8, Figs. 13–14, Appendix A1 equations aap1–aap5
   https://arxiv.org/src/0906.2794 -/
namespace BioProblems.Proofs.ItoTumorRotation
noncomputable section

theorem solution_ito (u v a b : ℝ) (h : u^2+v^2=1) :
    (a*u-b*v)^2+(b*u+a*v)^2-2*(u*(a*u-b*v)+v*(b*u+a*v))^2=b^2-a^2 := by
  have m : u*(a*u-b*v)+v*(b*u+a*v)=a := by linear_combination a*h
  rw [m]
  linear_combination (a^2+b^2)*h
theorem solution_dissipation (u v A D L : ℝ) (h : u^2+v^2=1) (ha : A ≤ 0)
    (hd : D ≤ 0) (hl : -30 ≤ L) (hh : L ≤ 30) :
    A*u^2+D*v^2+L*u*v+(2^2-10^2)/2 ≤ -33 := by
  have h1 : -1/2 ≤ u*v := by nlinarith [sq_nonneg (u+v)]
  have h2 : u*v ≤ 1/2 := by nlinarith [sq_nonneg (u-v)]
  have hx := mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg u)
  have hy := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg v)
  rcases le_total 0 L with k|k
  · nlinarith [mul_le_mul_of_nonneg_left h2 k]
  · nlinarith [mul_le_mul_of_nonpos_left h1 k]
theorem solution_missing_square : ((2:ℝ)^2-10^2)/2 = -48 ∧ ((2:ℝ)^2-10)/2 ≠ -48 := by norm_num
theorem solution_corrected_jacobian (b c x y : ℝ) (h : x=b*(1-c*y)) :
    b-2*b*c*y-x= -b*c*y := by rw [h];ring

end
end BioProblems.Proofs.ItoTumorRotation
