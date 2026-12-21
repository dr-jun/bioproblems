import BioProblems.Statements.BoneLogProbabilities
open BioProblems.Statements.BoneLogProbabilities

namespace BioProblems.Proofs.BoneLogProbabilities

/- PMC6482048, HCA methods, three probability functions after the TGFβ, RANKL and BDF equations · https://doi.org/10.1007/s11538-018-0416-4 -/
theorem solution_log_domain (w : ℝ) (h : 0 < w) :
    (0 ≤ 1-10/w ∧ 10/w ≤ 1) ↔ 10 ≤ w := by
  rw [sub_nonneg,div_le_iff₀ h]
  simp

theorem solution_counter : 1-10/(1:ℝ) < 0 ∧ 1 < 10/(1:ℝ) := by norm_num

theorem solution_clipped (z : ℝ) :
    0 ≤ clip z ∧ clip z ≤ 1 ∧ clip (1-z) = 1-clip z := by
  unfold clip
  constructor
  · exact le_min zero_le_one (le_max_left _ _)
  refine ⟨min_le_left _ _,?_⟩
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem solution_survival (w s : ℝ) (hw : 0 < w) :
    s*(10/w) ≤ 1 ↔ 10*s ≤ w := by rw [← mul_div_assoc,div_le_iff₀ hw,one_mul,mul_comm]

end BioProblems.Proofs.BoneLogProbabilities
