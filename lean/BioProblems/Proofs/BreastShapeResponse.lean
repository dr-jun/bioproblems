import BioProblems.Statements.BreastShapeResponse

noncomputable section
namespace BioProblems.Proofs.BreastShapeResponse
open BioProblems.Statements.BreastShapeResponse

theorem solution_inverse (r a f y : ℝ) :
    foldEstimate r a f = y ↔ r = (200*y-398+144*a+60*f)/11 := by
  unfold foldEstimate
  constructor <;> intro h <;> linarith

theorem solution_observational_equivalence (r a f r' a' f' : ℝ) :
    foldEstimate r a f = foldEstimate r' a' f' ↔
      11*(r-r') = 144*(a-a')+60*(f-f') := by
  unfold foldEstimate
  constructor <;> intro h <;> linarith

theorem solution_collision :
    foldEstimate 1 1 1 = foldEstimate 1 (3/4) (8/5) := by norm_num [foldEstimate]

theorem solution_robust (r a f x y z u v w : ℝ)
    (hx : |x| ≤ u) (hy : |y| ≤ v) (hz : |z| ≤ w) :
    |foldEstimate (r+x) (a+y) (f+z) - foldEstimate r a f| ≤
      foldEstimate (r+u) (a-v) (f-w) - foldEstimate r a f := by
  simp only [abs_le, foldEstimate] at *
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

end BioProblems.Proofs.BreastShapeResponse
