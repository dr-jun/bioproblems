import BioProblems.Statements.OmalizumabBreakEven
open BioProblems.Statements.OmalizumabBreakEven

namespace BioProblems.Proofs.OmalizumabBreakEven

/- PMC12285021 · UAS7 Markov model, economic evaluation, Table 3, Figs 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12285021/ -/
theorem solution_ratio (w c q : ℝ) (h : feasible c q) :
    c/q ≤ w ↔ 0 ≤ w*q-c := by
  rw [div_le_iff₀ (by linarith [h.2.2.1] : 0 < q)]; constructor <;> intro hw <;> linarith

theorem solution_all (w : ℝ) :
    (∀ c q, feasible c q → c ≤ w*q) ↔ 25202.655/0.155 ≤ w := by
  constructor
  · intro h
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.155)).mpr
      (h _ _ (by norm_num [feasible]))
  · intro h c q hc
    have hw : 0 ≤ w := by linarith
    apply hc.2.1.trans
    exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.155)).mp h).trans
      (mul_le_mul_of_nonneg_left hc.2.2.1 hw)

theorem solution_none (w : ℝ) (hw : 0 ≤ w) :
    (∀ c q, feasible c q → w*q < c) ↔ w < 25202.645/0.165 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.165)]
  constructor
  · intro h; exact h _ _ (by norm_num [feasible])
  · intro h c q hc
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc.2.2.2 hw) (h.trans_le hc.1)

theorem solution_display :
    (56053.51-30850.87 : ℝ) ≠ 25202.65 ∧ (56053.51-30850.87 : ℝ)/0.16 = 157516.5 ∧
    feasible (56053.514-30850.866) ((56053.514-30850.866)/160411.52) ∧
    (85698 : ℝ) < 25202.645/0.165 ∧ (25202.655/0.155 : ℝ) < 2*85698 := by
  norm_num [feasible]

end BioProblems.Proofs.OmalizumabBreakEven
