import BioProblems.Statements.ClonalStagnationLimit
open BioProblems.Statements.ClonalStagnationLimit

/- Path entropy (1)–(2), Galton–Watson extension, selection (3)–(7), Figs. 3–4.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9969436.1/PMC9969436.1.xml -/
namespace BioProblems.Proofs.ClonalStagnationLimit
noncomputable section

theorem solution_replication_floor {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (k : ℕ) :
    1/2 ≤ division s k ∧ division s k ≤ 1 := by
  have hp : 0 ≤ 1-s := by linarith
  have h0 := pow_nonneg hp k
  have h1 := pow_le_one₀ hp (show 1-s ≤ 1 by linarith) (n := k)
  unfold division
  constructor <;> linarith

theorem solution_mutation_threshold (s u : ℝ) (k : ℕ) :
    1 < (2-u)*division s k ↔ (2-u)*(1-s)^k < 2*(1-u) := by
  unfold division
  constructor <;> intro h <;> linarith

theorem solution_high_disorder (u : ℝ) (h : 0 < u) (k : ℕ) :
    division 0 k = 1/2 ∧ (2-u)*division 0 k < 1 := by
  simp only [division, sub_zero, one_pow]
  constructor <;> linarith

theorem solution_absolute_correction {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ |a-b|/(a+b) ∧ |a-b|/(a+b) < 1 := by
  have ht : 0 < a+b := by linarith
  refine ⟨div_nonneg (abs_nonneg _) ht.le, (div_lt_one ht).mpr ?_⟩
  rw [abs_lt]
  constructor <;> linarith

theorem solution_edge_score : ((1:ℝ)-2)/(1+2) < 0 ∧
    ((1:ℝ)^2-1)/((1:ℝ)^2+1)=0 := by norm_num

end
end BioProblems.Proofs.ClonalStagnationLimit
