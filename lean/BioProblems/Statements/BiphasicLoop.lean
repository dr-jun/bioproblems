import Mathlib

/- J-graph definitions, syst_main, (A0), (A1), biphasic-stable, cor:summary, ex:biorxiv2.
   https://arxiv.org/src/2403.13862 -/
namespace BioProblems.Statements.BiphasicLoop
noncomputable section

def bend (y : ℝ) := y^2/(40*(1+y^2))
def bendSlope (y : ℝ) := y/(20*(1+y^2)^2)
def gain (q : ℝ) := -q/(1-q)
def V (x y z : ℝ) := 7*x^2+8*y^2+11*z^2+6*x*y+10*x*z+14*y*z
theorem nonvacuous : gain (bendSlope (-1)) * gain (bendSlope 1) < 0 := by
  norm_num [gain,bendSlope]

end
end BioProblems.Statements.BiphasicLoop
