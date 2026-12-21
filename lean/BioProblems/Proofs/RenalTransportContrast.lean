import BioProblems.Statements.RenalTransportContrast
open BioProblems.Statements.RenalTransportContrast

namespace BioProblems.Proofs.RenalTransportContrast

/- PMC8246729, Methods R definition and CKD criterion, Tables 1–2, Fig 2 · https://doi.org/10.1002/cpt.1205 -/
theorem solution_threshold (s o : ℝ) (ho : 0 < o) :
    Pass s o ↔ 4*o ≤ 5*s ∧ 5*s ≤ 6*o := by
  unfold Pass
  rw [le_div_iff₀ ho,div_le_iff₀ ho]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem solution_table_one (s o : ℝ) (hs : 1.875 ≤ s) (ho : o ≤ 1.835)
    (hp : 0 < o) : 0.975 < s/o := by rw [lt_div_iff₀ hp]; linarith

theorem solution_correction :
    (1.88 : ℝ)/1.83 = 188/183 ∧ (1.025 : ℝ) ≤ 188/183 ∧ (188/183 : ℝ) < 1.035 ∧
    (1.83 : ℝ)/1.88 < 0.975 := by norm_num

theorem solution_overlap :
    (Pass 2.55 2.72 ∧ Pass 3.18 2.72) ∧
    (Pass 2.20 2.72 ∧ Pass 2.75 2.72) ∧
    (Pass 2.43 2.72 ∧ Pass 3.03 2.72) ∧
    (¬ Pass 1.44 0.81 ∧ Pass 0.93 0.81) ∧
    (¬ Pass 1.58 0.78 ∧ Pass 0.90 0.78) ∧
    (¬ Pass 1.58 1.11 ∧ ¬ Pass 1.36 0.92) := by norm_num [Pass]

end BioProblems.Proofs.RenalTransportContrast
