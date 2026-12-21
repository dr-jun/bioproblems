import Mathlib

namespace BioProblems.Statements.TransitDelayCrossing

/- arXiv:1705.08396 · Stability Analysis, Thm. stab.prop.disc, char.eq.disc, char.eq.distr, Appendix coef.disc1–2 · https://arxiv.org/abs/1705.08396 -/
noncomputable def modulusSq (a b t : ℝ) := t*(t-b)^2+a^2*t^2
theorem nonvacuous : modulusSq 2 1 1=4 := by norm_num [modulusSq]

end BioProblems.Statements.TransitDelayCrossing
