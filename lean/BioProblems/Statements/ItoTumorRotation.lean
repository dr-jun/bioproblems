import Mathlib

/- LaTeX labels 3–8, Figs. 13–14, Appendix A1 equations aap1–aap5
   https://arxiv.org/src/0906.2794 -/
namespace BioProblems.Statements.ItoTumorRotation
noncomputable section

def drift (x y : ℝ) := (1181:ℝ)/10000 - 3747/10000*x+1184/100000*x*y
def lineX (y : ℝ) := (1636:ℝ)/1000*(1-2/1000*y)
theorem nonvacuous : drift (lineX 20) 20 < 0 ∧ 0 < drift (lineX 30) 30 := by
  norm_num [drift,lineX]

end
end BioProblems.Statements.ItoTumorRotation
