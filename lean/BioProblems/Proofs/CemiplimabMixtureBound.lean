import BioProblems.Statements.CemiplimabMixtureBound
open BioProblems.Statements.CemiplimabMixtureBound

namespace BioProblems.Proofs.CemiplimabMixtureBound

/- PMC10880349 · Base-case analysis, Table 3, Fig. 3, supplementary PSA · https://pmc.ncbi.nlm.nih.gov/articles/PMC10880349/ -/
theorem solution_mixture (w p : ℝ) (hw : w ≤ 150000) (hp : 0 ≤ p) (hu : p ≤ 1) :
    35788.3 ≤ gap w ((1-p)*0.3789+p*0.9223) ((1-p)*149890.5+p*174133.3) := by
  unfold gap
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hw)]

theorem solution_break_even (w c q p : ℝ) (hp : 0 < p) (x : ℝ) :
    gap w q (c-x*p) ≤ 0 ↔ gap w q c / p ≤ x := by
  rw [div_le_iff₀ hp]
  unfold gap
  constructor <;> intro h <;> linarith

theorem solution_years :
    gap 150000 1.7099 174133.3 < 0 ∧ 0 < gap 150000 0.9223 174133.3 ∧
    0 < gap 150000 0.5779 149890.5 := by norm_num [gap]

theorem solution_ratio (x y p a b : ℝ) (hp : 0 < p) (hu : p < 1)
    (hx : 0 < x) (hy : 0 < y) (hab : b < a) :
    b < ((1-p)*x*a+p*y*b)/((1-p)*x+p*y) ∧
    ((1-p)*x*a+p*y*b)/((1-p)*x+p*y) < a := by
  have hh : 0 < 1-p := by linarith
  have hz : 0 < (1-p)*x+p*y := by positivity
  rw [lt_div_iff₀ hz,div_lt_iff₀ hz]
  constructor
  · linarith [mul_pos (mul_pos hh hx) (sub_pos.mpr hab)]
  · linarith [mul_pos (mul_pos hp hy) (sub_pos.mpr hab)]

end BioProblems.Proofs.CemiplimabMixtureBound
