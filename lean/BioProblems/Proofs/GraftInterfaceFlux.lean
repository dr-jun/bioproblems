import BioProblems.Statements.GraftInterfaceFlux

noncomputable section
namespace BioProblems.Proofs.GraftInterfaceFlux
open BioProblems.Statements.GraftInterfaceFlux

theorem solution_printed : flux (3/4) (-2) (-2)=1/2 ∧ flux 3 1 2=1 := by norm_num [flux]
theorem solution_corrected (z : ℝ) :
    flux (3/4) (-2*z) (-z/2-z)=0 ∧ flux 3 (z/2) (z+z/2)=0 := by
  unfold flux
  constructor <;> ring
theorem solution_only (b : ℝ) (h : flux (3/4) (-2) (-b-1)=0) : b=1/2 := by
  unfold flux at h
  linarith
theorem solution_radial_counter (j : ℝ) (h : 3 < j) : 1 < j/2*(j/2)^2 := by
  have hk : 1 < j/2 := by linarith
  exact one_lt_mul_of_lt_of_le hk (by nlinarith)
theorem solution_radial_fix (j : ℝ) (h : 0 < j) :
    4/j^2*(j/2)^2=1 ∧ 4/j^2*(j/2)=2/j := by
  constructor <;> field_simp <;> ring
theorem solution_dissipation (s u v : ℝ) (hs : 0 ≤ s) :
    u*(s*(v-u))+v*(s*(u-v))= -s*(u-v)^2 ∧ -s*(u-v)^2 ≤ 0 := by
  exact ⟨by ring,mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)⟩

end BioProblems.Proofs.GraftInterfaceFlux
