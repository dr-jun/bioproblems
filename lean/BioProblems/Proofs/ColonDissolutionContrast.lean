import BioProblems.Statements.ColonDissolutionContrast

noncomputable section
namespace BioProblems.Proofs.ColonDissolutionContrast
open BioProblems.Statements.ColonDissolutionContrast

theorem solution_gain {g m : ℝ} (hg : 0 < g) (hm : 0 < m) (σ : ℝ) :
    covR (g*σ) (g*m)=covR σ m := by unfold covR; field_simp
theorem solution_background {b σ m : ℝ} (hb : 0 < b) (hs : 0 < σ) (hm : 0 < m) :
    covR σ (m+b)<covR σ m := by
  unfold covR
  exact div_lt_div_of_pos_left (by positivity) hm (by linarith)
theorem solution_reverse (x y t : ℝ) (hu : x < y) (ht : 0 < t) :
    (x-y)/t < 0 ∧ (y-x)/t > 0 ∧ (x-y)/t = -((y-x)/t) := by
  rw [← neg_div]
  exact ⟨div_neg_of_neg_of_pos (by linarith) ht,div_pos (by linarith) ht,by ring⟩
theorem solution_volume : (37.42:ℝ) > 37.29 ∧ (30.23:ℝ)<32.16 ∧
    (25.68:ℝ)<26.52 ∧ (31.98:ℝ)<32.35 := by norm_num

end BioProblems.Proofs.ColonDissolutionContrast
