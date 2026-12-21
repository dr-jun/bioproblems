import BioProblems.Statements.SpheroidShellAmbiguity
open BioProblems.Statements.SpheroidShellAmbiguity

namespace BioProblems.Proofs.SpheroidShellAmbiguity

/- PMC6976547 · Eqs. 1–4, spheroid growth with and without contact inhibition · https://pmc.ncbi.nlm.nih.gov/articles/PMC6976547/ -/
theorem solution_full_inverse (r L p n : ℝ) :
    0≤n ∧ n≤p ∧ p≤r^3 ∧ (r+L)^3=2*r^3-p-n ↔
    0≤n ∧ 2*n≤budget r L ∧ budget r L-r^3≤n ∧ p=budget r L-n := by
  unfold budget
  constructor <;> rintro ⟨h,k,j,u⟩ <;> exact ⟨h, by linarith,by linarith, by linarith⟩
theorem solution_feasible (r L : ℝ) (hl : 0≤L) :
    (∃ p n : ℝ, 0≤n ∧ n≤p ∧ p≤r^3 ∧ (r+L)^3=2*r^3-p-n) ↔
    (r+L)^3≤2*r^3 := by
  constructor
  · rintro ⟨p,n,h,j,_,k⟩
    linarith
  · intro h
    have h1 : r^3≤(r+L)^3 := by
      nlinarith [mul_nonneg hl (sq_nonneg (2*r+L)),pow_nonneg hl 3]
    exact ⟨budget r L,0,le_rfl,by unfold budget; linarith,by unfold budget; linarith,by unfold budget; ring⟩

end BioProblems.Proofs.SpheroidShellAmbiguity
