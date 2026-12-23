import BioProblems.Statements.BiliaryInternationalGrid
open BioProblems.Statements.BiliaryInternationalGrid

namespace BioProblems.Proofs.BiliaryInternationalGrid

/- PMC12375827 · Cost inputs, Table 2, Section 3.3, Fig. 4, Supplementary Table S5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12375827/ -/
theorem solution_grid :
    ¬ wins 37663 64422.63 ∧
    ¬ wins 49261 54471.38 ∧ wins 49261 40041.26 ∧
    ¬ wins 229044 258864.20 ∧ wins 229044 153143.68 ∧
    ¬ wins 112250 158116.08 ∧ wins 112250 107483.81 := by norm_num [wins]

theorem solution_threshold (c q w p r : ℝ) (hq : 0 < q) (hp : 0 < p) :
    (wins w ((c-r*p)/q) ↔ (c-w*q)/p < r) ∧
    ((c-r*p)/q = w ↔ r = (c-w*q)/p) := by
  unfold wins
  rw [div_lt_iff₀ hq, div_lt_iff₀ hp, div_eq_iff hq.ne', eq_div_iff hp.ne']
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_swiss_counter (a b c : ℝ)
    (ha : 866967.765 ≤ a) (hb : b ≤ 763220.835) (hc : 664438.335 ≤ c) :
    4964.43 ≤ a+c-2*b ∧ a+c ≠ 2*b := by
  constructor <;> linarith

theorem solution_swiss_affine (a d : ℝ) :
    ((a-2*d)+(a-4*d))/2 = a-3*d ∧
    ((866967.77 : ℝ)+664438.34)/2 = 765703.055 := by
  constructor <;> ring

end BioProblems.Proofs.BiliaryInternationalGrid
