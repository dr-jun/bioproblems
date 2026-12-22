import BioProblems.Statements.TumourVoxelTail
open BioProblems.Statements.TumourVoxelTail

namespace BioProblems.Proofs.TumourVoxelTail

/- PMC6712764 · Eqs. (1)–(7), diffusion ellipsoid, voxel transitions, boundary conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC6712764/ -/
theorem solution_gaussian (x D t : ℝ) (hd : 0 < D) (ht : 0 < t) :
    0 < Real.exp (-(x^2)/(4*D*t))/Real.sqrt (4*Real.pi*D*t) := by positivity
theorem solution_tail (p : ℝ) (hp : 0 ≤ p) (hq : p < 1) :
    coverage p < 1 ∧ 1-coverage p ≤ 3*(1-p) := by
  unfold coverage
  have he : 0 < (1-p)*(1+p+p^2) := mul_pos (by linarith) (by positivity)
  constructor
  · linarith
  · nlinarith [mul_nonneg (sq_nonneg (1-p)) (show 0 ≤ p+2 by linarith)]
theorem solution_correct (a b c d e : ℝ) (h : a+6*b+12*c+8*d+e=1) :
    a+e+6*b+12*c+8*d=1 ∧ (0 < e → a+6*b+12*c+8*d < 1) := by
  exact ⟨by linarith,fun _ => by linarith⟩
theorem solution_multi (m eps : ℝ) (n : ℕ) (hm : 0 ≤ m) (he : 0 ≤ eps) (hu : eps ≤ 1) :
    0 ≤ m*(1-eps)^n ∧ m*(1-eps)^n ≤ m := by
  have h : 0 ≤ 1-eps := by linarith
  exact ⟨by positivity,mul_le_of_le_one_right hm (pow_le_one₀ h (by linarith))⟩
theorem solution_time : (2:ℝ)*3*2 ≠ 2*3 ∧ ∀ a l t : ℝ, a*l*t = t*(a*l) := by
  exact ⟨by norm_num,fun _ _ _ => by ring⟩
theorem solution_mass_bound (D t L : ℝ) (hD : 0 < D) (ht : 0 < t) (hL : 0 < L) :
    0 < L * (Real.exp (-(3*L)^2/(4*D*t))/Real.sqrt (4*Real.pi*D*t)) := by
  positivity
theorem solution_fick (x : ℝ) :
    (2:ℝ)*1+2*x*0+(1+x^2)*0 ≠ 2*x*0+(1+x^2)*0 ∧
    2*1+2*x*0+(1+x^2)*0-(2*1+2*x*0) = 2*x*0+(1+x^2)*0 := by
  norm_num

end BioProblems.Proofs.TumourVoxelTail
