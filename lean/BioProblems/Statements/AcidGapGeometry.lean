import Mathlib

namespace BioProblems.Statements.AcidGapGeometry

/- GG-pde, thm_1, F:LO, thm_2, UU and slow layer analysis
   https://arxiv.org/src/1807.10431 -/

noncomputable def gapWidth (a k : ℝ) := Real.log (a/2)/k
noncomputable def rightDensity (a k z : ℝ) := max 0 (1-a/2*Real.exp (-k*z))
noncomputable def layer (h j D u c v f : ℝ) := h^2*j^2*D*u+h*j*c*v+f
theorem nonvacuous : 0 < gapWidth 4 1 := by
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

end BioProblems.Statements.AcidGapGeometry
