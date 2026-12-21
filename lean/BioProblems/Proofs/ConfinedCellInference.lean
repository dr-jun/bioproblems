import BioProblems.Statements.ConfinedCellInference
open BioProblems.Statements.ConfinedCellInference

namespace BioProblems.Proofs.ConfinedCellInference

/- PMC7896326 · Eq. 1, Figs. 3–5, Contact acceleration maps and Underdamped Langevin Inference · https://pmc.ncbi.nlm.nih.gov/articles/PMC7896326/ -/
theorem solution_identify (x v w A B f g : ℝ) (hx : x≠0) (hn : w≠v)
    (h : drift x v f g=A) (k : drift x w f g=B) :
    f=(w*A-v*B)/(x*(w-v)) ∧ g=(B-A)/(w-v) := by
  rw [← h,← k]
  unfold drift
  rw [eq_div_iff (mul_ne_zero hx (sub_ne_zero.mpr hn)),eq_div_iff (sub_ne_zero.mpr hn)]
  constructor <;> ring
theorem solution_rank_loss (x v f g t : ℝ) :
    drift x v (f+t*v) (g-t*x)=drift x v f g := by unfold drift; ring
theorem solution_duplicate : ¬ ∃ u v : ℝ, u*1+v*1=2 ∧ u*1+v*1=5 := by
  rintro ⟨u,v,h,k⟩
  linarith
theorem solution_separation (x v f g : ℝ) :
    drift x v f g-drift (-x) (-v) f g=2*drift x v f g := by unfold drift; ring

end BioProblems.Proofs.ConfinedCellInference
