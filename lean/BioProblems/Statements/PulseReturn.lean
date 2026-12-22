import Mathlib

namespace BioProblems.Statements.PulseReturn

/- arXiv:2502.19878 · Eqs map, fp_alpha, jacobian, Schur and m-cycle · https://arxiv.org/src/2502.19878 -/
noncomputable def step (x y z d : ℝ) : ℝ × ℝ × ℝ :=
  ((x+d)* (1/2),(x+d+y)*(1/4),(x+d+2*y+z)*(1/8))

noncomputable def state (t : ℝ) : ℝ × ℝ × ℝ := (1+t/3,2/3+2*t/15,10/21+2*t/45)

theorem nonvacuous : step 1 (2/3) (10/21) 1 = state 0 := by norm_num [state,step]

end BioProblems.Statements.PulseReturn
