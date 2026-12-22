import BioProblems.Statements.InteractionOutlierCalibration

noncomputable section
namespace BioProblems.Proofs.InteractionOutlierCalibration
open BioProblems.Statements.InteractionOutlierCalibration

theorem solution_tail (u : ℝ) (hu : 0<u) :
    upper (5*u) (4*u) 1 = u ∧ |upper 0 (4*u) 1| = 4*u := by
  unfold upper
  rw [zero_sub,abs_div,abs_neg,abs_of_pos (by positivity : 0<4*u), abs_one]
  constructor <;> ring
theorem solution_decision (t : ℝ) (h : 1<t^2) :
    1/5 < 16/5*t^2/(3+t^2) ∧ 16/5*t^2/(3+t^2) < 16/5 := by
  have hp : 0 < 3+t^2 := by positivity
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith
theorem solution_lower_outlier (s : ℝ) (hs : 0 < s) :
    upper s (4*s/5) (s/Real.sqrt 5) = 1/Real.sqrt 5 ∧
    |upper 0 (4*s/5) (s/Real.sqrt 5)| = 4/Real.sqrt 5 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h₁ : 0 < Real.sqrt 5 := by positivity
  unfold upper
  rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity))]
  constructor <;> field_simp <;> nlinarith
theorem solution_two_sided (x m s : ℝ) :
    |upper x m s| = max (upper x m s) (-upper x m s) := by
  unfold upper
  rw [abs_eq_max_neg]
theorem solution_ties (n : ℝ) (hn : 0<n) : 0/n=0 ∧ (n+1)/(n+1)=1 := by
  exact ⟨zero_div _, div_self (by positivity)⟩
theorem solution_rank (k n : ℝ) (h : 0≤k) (h' : k≤n) :
    0 < (k+1)/(n+1) ∧ (k+1)/(n+1) ≤ 1 := by
  have hn := h.trans h'
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0<n+1)).mpr (by linarith)⟩

end BioProblems.Proofs.InteractionOutlierCalibration
