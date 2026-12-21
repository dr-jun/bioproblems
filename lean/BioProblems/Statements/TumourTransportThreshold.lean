import Mathlib

namespace BioProblems.Statements.TumourTransportThreshold

/- arXiv 1508.00437, Linear Stability Analysis, shapeperturbation:ODE, K1computed, criticalA:specificchoice and signXY
   https://arxiv.org/src/1508.00437 -/

/-- Three-dimensional relative-mode growth, with l = 2, D = 1 and P = 1/10.
    a is apoptosis minus the surface term, w = 1+2λ, b = 1/q. -/
noncomputable def shapeRate (a w c b y χ : ℝ) :=
  2*a/3+w*c*(b*(2*χ-5/10)-y*(2*χ-5/10))
noncomputable def printedShift (w c b y χ : ℝ) :=
  3*w*c*(b*(1/4-χ)+y*(χ-3/20))
noncomputable def trueShift (w c b y χ : ℝ) := 3*w*c*(b-y)*(1/4-χ)

theorem nonvacuous : shapeRate 0 1 1 1 (3/4) (3/10) > 0 := by
  norm_num [shapeRate]

end BioProblems.Statements.TumourTransportThreshold
