import BioProblems.Statements.DisseminationExit
open BioProblems.Statements.DisseminationExit

namespace BioProblems.Proofs.DisseminationExit

/- PMC4772546, Eqs. 1–5, 10–12 and 15, initial data, Supplementary Table S1 · https://doi.org/10.1038/srep22498 -/
theorem solution_residual (S q K : ℝ) (hs : 0 < S) :
    0 ≤ exitStep S q K ↔ q*K ≤ 1 := by
  rw [exitStep, mul_nonneg_iff_of_pos_left hs, sub_nonneg]

theorem solution_jump_budget (S R M x y d : ℝ) :
    S*(1-x)+R*(1-y)+(M+x*(1-d)*S+y*R+y*M) =
    S+R+M+y*M-x*d*S := by ring

theorem solution_cap (S q K : ℝ) (hs : 0 ≤ S) :
    0 ≤ S*(1-min 1 (q*K)) ∧ (q*K ≤ 1 → S*(1-min 1 (q*K)) = exitStep S q K) := by
  exact ⟨mul_nonneg hs (sub_nonneg.mpr (min_le_left _ _)),
    fun h => by rw [min_eq_right h,exitStep]⟩

theorem solution_exit_interval (known ambiguous x : ℝ) (h : 0 ≤ x) (k : x ≤ ambiguous) :
    known ≤ known+x ∧ known+x ≤ known+ambiguous := by constructor <;> linarith

end BioProblems.Proofs.DisseminationExit
