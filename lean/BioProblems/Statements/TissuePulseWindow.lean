import Mathlib

namespace BioProblems.Statements.TissuePulseWindow

/- PMC12396768, §3 (7), §4.1 (4)–(16), Prop. 4.4, §4.2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12396768.1/PMC12396768.1.xml -/

noncomputable def window (a b : ℝ) := a + 2*(b-a)^2/(9*b)

theorem nonvacuous : (1:ℝ)*1 < window 1 4 * window 1 4 ∧
    (1:ℝ) < 5/4 ∧ 5/4 < window 1 4 := by norm_num [window]

end BioProblems.Statements.TissuePulseWindow
