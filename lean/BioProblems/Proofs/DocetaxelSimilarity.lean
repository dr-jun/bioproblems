import BioProblems.Statements.DocetaxelSimilarity
open BioProblems.Statements.DocetaxelSimilarity

namespace BioProblems.Proofs.DocetaxelSimilarity

/- PMC9704015 · Eqs 1–7, Tables 2, 4, 5 · https://pmc-oa-opendata.s3.amazonaws.com/PMC9704015.1/PMC9704015.1.xml -/
theorem solution_relabel (x y : ℝ) (h : 0 < x) :
    100*y/x = gain x y + 100 := by unfold gain; field_simp; ring
theorem solution_table :
    34.05 < gain 0.91 1.22 ∧ gain 0.91 1.22 < 34.15 ∧
    283.45 < gain 0.91 3.49 ∧ gain 0.91 3.49 < 283.55 := by norm_num [gain]
theorem solution_balance (e d m p : ℝ) (hm : 0 < m) (hd : 0 < d) (hp : 0 < p) :
    100*e/m*(100*m/(p+d))=100*e/d*(100*d/(p+d)) := by field_simp
theorem solution_similarity (x : ℝ) (hx : 0 ≤ x) :
    50*(Real.log (100/Real.sqrt (1+x))/Real.log 10) ≥ 50 ↔ x ≤ 99 := by
  have h := Real.log_pos (show (1:ℝ) < 10 by norm_num)
  have hp : 0 < Real.sqrt (1+x) := by positivity
  rw [ge_iff_le]
  rw [show ∀ t : ℝ, 50 ≤ 50*t ↔ 1 ≤ t from fun t => by constructor <;> intro a <;> linarith,
    le_div_iff₀ h,one_mul,Real.log_le_log_iff (by norm_num) (by positivity),le_div_iff₀ hp]
  have hs := Real.sq_sqrt (show 0 ≤ 1+x by positivity)
  constructor <;> intro g <;> nlinarith

end BioProblems.Proofs.DocetaxelSimilarity
