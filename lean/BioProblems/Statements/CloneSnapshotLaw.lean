import Mathlib

namespace BioProblems.Statements.CloneSnapshotLaw

/- Minimal models, hazard_X, hazard_Y, mABY, Appendix A appx1 and mABX_appendixA2
   https://arxiv.org/src/2004.12902 -/

noncomputable def prefixRate (a b c d : ℝ) := a*b+c*d

theorem nonvacuous : ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    prefixRate a b c d = 2 := by exact ⟨1,1,1,1,by norm_num [prefixRate]⟩

end BioProblems.Statements.CloneSnapshotLaw
