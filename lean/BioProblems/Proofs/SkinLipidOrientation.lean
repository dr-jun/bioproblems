import BioProblems.Statements.SkinLipidOrientation
open BioProblems.Statements.SkinLipidOrientation

namespace BioProblems.Proofs.SkinLipidOrientation

/- PMC9050718, Eq. (1), Fig. 4a–f, order parameter and free energy of extraction · https://pmc.ncbi.nlm.nih.gov/articles/PMC9050718/ -/
theorem solution_extrema (x : ℝ) (h : x^2≤1) :
    -1/2≤orientation x ∧ orientation x≤1 ∧ orientation (-x)=orientation x := by
  unfold orientation
  constructor
  · nlinarith [sq_nonneg x]
  constructor
  · linarith
  · ring

theorem solution_antiparallel :
    orientation (-1)=1 ∧ orientation (-1) ≠ -1/2 ∧ orientation 0= -1/2 := by norm_num [orientation]

theorem solution_correct (x : ℝ) :
    (orientation x= -1/2 ↔ x=0) ∧ (orientation x=1 ↔ x=1 ∨ x= -1) := by
  unfold orientation
  constructor
  · constructor
    · intro h
      have hx : x*x=0 := by linarith
      exact (mul_eq_zero.mp hx).elim id id
    · intro h; rw [h]; norm_num
  · constructor
    · intro h
      have hx : (x-1)*(x+1)=0 := by linarith
      rcases mul_eq_zero.mp hx with h'|h'
      · left;linarith
      · right;linarith
    · rintro (rfl|rfl) <;> norm_num

theorem solution_zero : (orientation 1+2*orientation 0)/3=0 := by norm_num [orientation]

theorem solution_mixture (p x y a : ℝ) (hp : 0≤p) (h : a=(1-p)*x+p*y)
    (hl : -1/2≤y) (hu : y≤1) :
    x-a=p*(x-y) ∧ x-a≤p*(x+1/2) ∧ a-x≤p*(1-x) := by
  rw [h]
  exact ⟨by ring,by nlinarith [mul_le_mul_of_nonneg_left hl hp],
    by nlinarith [mul_le_mul_of_nonneg_left hu hp]⟩

theorem solution_nonidentification :
    (1-1/2)*(1/2)+(1/2)*(0:ℝ)=1/4 ∧
    (1-1/4)*(1/2)+(1/4)*(-1/2:ℝ)=1/4 := by norm_num

end BioProblems.Proofs.SkinLipidOrientation
