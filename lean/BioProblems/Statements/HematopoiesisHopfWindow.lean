import Mathlib

/- problem, parameters, uniformlaw, systempureimaginaryroot, conditionhopfbifurcation and theoremhopfbifurcation
   https://arxiv.org/src/0904.2493 -/
namespace BioProblems.Statements.HematopoiesisHopfWindow
noncomputable section

def hopfTest (c q : ℝ) := c+q/20-1/2
theorem nonvacuous : hopfTest (9/20) 1 = 0 := by norm_num [hopfTest]

end
end BioProblems.Statements.HematopoiesisHopfWindow
