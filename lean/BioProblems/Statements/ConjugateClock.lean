import Mathlib

namespace BioProblems.Statements.ConjugateClock

/- Models (1a)–(4b), Table 1, Figs. 2–6, extinction and damping
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11698905.1/PMC11698905.1.xml -/

noncomputable def release (a b c : ℝ) : ℝ × ℝ := (a*c,b*c)

theorem nonvacuous : ∃ a b r h : ℝ, 0 < a ∧ 0 < b ∧ 0 < r ∧
    0 < h ∧ h = a*(7/4)-r*b := by exact ⟨2,1,3,1/2,by norm_num⟩

end BioProblems.Statements.ConjugateClock
