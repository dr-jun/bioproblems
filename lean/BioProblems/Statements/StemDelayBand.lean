import Mathlib

namespace BioProblems.Statements.StemDelayBand

/- eq:one-ge-circuit, Figures 1c–d and 2, text following Figure 2 · https://arxiv.org/abs/1306.2538 -/
def straddles (l u e : ℝ) : Prop := l ≤ e ∧ e ≤ u
theorem nonvacuous : straddles 0 2 1 ∧ (0:ℝ) < 2 := by norm_num [straddles]

end BioProblems.Statements.StemDelayBand
