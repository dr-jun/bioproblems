import BioProblems.Statements.FlashOxygenYield
open BioProblems.Statements.FlashOxygenYield

namespace BioProblems.Proofs.FlashOxygenYield

/- PMC12024430, reactions 1–7, Eq 8 and Figs 3–6 · https://doi.org/10.3390/antiox14040406 -/
theorem solution_threshold (n g : ℝ) (hg : 0<g) :
    3/100 ≤ used n g ↔ 10000/(53*g) ≤ n := by
  rw [used,div_le_iff₀ (by positivity : 0 < 53*g)]
  constructor <;> intro h <;> linarith
theorem solution_pulse : (44:ℝ)*13.6/20<30 ∧ (30:ℝ)<45*13.6/20 := by norm_num
theorem solution_counter : 1/(60000:ℝ)>2/1000000000 := by norm_num
theorem solution_scale (k c : ℝ) (hk : 0<k) (hc : 0<c) :
    1/(k*c)≤2/1000000000 ↔ 500000000≤k*c := by
  rw [div_le_iff₀ (by positivity)];constructor <;> intro h <;> linarith

end BioProblems.Proofs.FlashOxygenYield
