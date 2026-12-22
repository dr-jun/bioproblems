import BioProblems.Statements.PolymerLoadingFrontier

noncomputable section
namespace BioProblems.Proofs.PolymerLoadingFrontier
open BioProblems.Statements.PolymerLoadingFrontier

theorem solution_order {a b m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    pct a m ≤ pct b n ↔ a*n ≤ b*m := by
  rw [pct,pct,div_le_div_iff₀ hm hn,mul_assoc,mul_assoc,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<100)]

theorem solution_high_loading_counter : pct 960 1100 > 76 ∧ pct 960 1100 > 58.3 ∧
    pct 220 400 < 61.2 := by norm_num [pct]

theorem solution_chain_count {n : ℝ} (lo : 200≤n) (hi : n≤400) :
    1/2 ≤ 200/n ∧ 200/n ≤ 1 ∧ 200/n < 2 := by
  have hn : 0 < n := by linarith
  rw [le_div_iff₀ hn,div_le_iff₀ hn,div_lt_iff₀ hn]; constructor
  · linarith
  · constructor <;> linarith

theorem solution_surface : pct 346 1000 = 34.6 ∧ pct 346 1000 ≠ 35.6 ∧
    pct 556 1000 + pct 346 1000 + pct 98 1000 = 100 := by norm_num [pct]

theorem solution_median : (6.14:ℝ)<9.03 ∧ (9.03:ℝ)<9.99 ∧
    ((6.14:ℝ)+9.03+9.99)/3 ∈ Set.Ioo 8.38 8.39 ∧ (9.03:ℝ) ≠ 8.39 := by
  norm_num [Set.mem_Ioo]

end BioProblems.Proofs.PolymerLoadingFrontier
