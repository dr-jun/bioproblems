import Mathlib

/- eq:TE_1, eq:TE_2, tab:params, Figs. 1–2 and perturbation example
   https://arxiv.org/src/1507.06614 -/
namespace BioProblems.Statements.EffectorRadiusScale
noncomputable section

def branch (g a h v : ℝ) := g*(a*h+v/100)
def scale (r : ℝ) := (3/100)*13000*r

theorem nonvacuous : (57/100:ℝ) ∈ Set.Icc (57/100:ℝ) (3/5) ∧ scale 1 = 390 := by
  norm_num [scale]

end
end BioProblems.Statements.EffectorRadiusScale
