import Mathlib

namespace BioProblems.Statements.LumenPumpBoundary

/- 2601.08975 · LaTeX Cpbl, xjssp1, fj1, Gionp2 and papab, Appendix parameter tables -/
noncomputable def volumeGap (o c : ℝ) := o^2-4*c
theorem nonvacuous : volumeGap 300 (149*(147+3)) = 600 := by norm_num [volumeGap]

end BioProblems.Statements.LumenPumpBoundary
