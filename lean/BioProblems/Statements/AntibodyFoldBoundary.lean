import Mathlib

namespace BioProblems.Statements.AntibodyFoldBoundary

/- arXiv:1006.5069 · System 1, Eq. 2, Table 1, bifurcation analysis lines 300–321, arXiv v1 · https://arxiv.org/abs/1006.5069 -/
noncomputable def balance (a e w : ℝ) : ℝ := (1-w)*(e+a*w)
theorem nonvacuous : balance 2 1 (1/4) = 9/8 := by norm_num [balance]

end BioProblems.Statements.AntibodyFoldBoundary
