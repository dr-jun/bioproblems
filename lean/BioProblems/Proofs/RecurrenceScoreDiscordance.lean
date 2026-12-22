import BioProblems.Statements.RecurrenceScoreDiscordance

noncomputable section
namespace BioProblems.Proofs.RecurrenceScoreDiscordance
open BioProblems.Statements.RecurrenceScoreDiscordance

theorem solution_printed (n x g a : ℝ) :
    score n x (x^2) g a - score n x x g a = 988*93/1000000*x*(x-1) := by
  unfold score
  ring
theorem solution_case : score 0 12 (12^2) 2 54 > 3.86 ∧
    2.605 < score 0 12 12 2 54 ∧ score 0 12 12 2 54 < 2.615 := by norm_num [score]
theorem solution_capped (x y n a g : ℝ) (h : x<y) (hy : y ≤ 30) :
    score n x x g a < score n y y g a := by
  unfold score
  have : 0 < (y-x)*(93-y-x) := mul_pos (by linarith) (by linarith)
  linarith
theorem solution_discordance (w : ℝ) :
    (0 < 63*(1-w)-35*w ↔ w < 63/98) ∧
    (0 < 75*(1-w)-36*w ↔ w < 75/111) := by
  constructor <;> constructor <;> intro h <;> linarith
theorem solution_late : (669:ℕ)>634 ∧ (668:ℕ)>632 ∧ (631:ℕ)>568 ∧ (636:ℕ)>561 := by decide

end BioProblems.Proofs.RecurrenceScoreDiscordance
