import Mathlib

/- sys2, nondimpars, thmstb, equz, lemmaB, thmhop, paramuphopf and thmbt
   https://arxiv.org/src/2410.08034 -/
namespace BioProblems.Statements.CarMemoryHopfExclusion
noncomputable section

def cubicGap (a b e h f w : ℝ) :=
  (a+b-f)*(e*h-(a+b)*f)-e*(b*h-w)
theorem nonvacuous : cubicGap 1 1 1 1 (-1) (1/2) > 0 := by norm_num [cubicGap]

end
end BioProblems.Statements.CarMemoryHopfExclusion
