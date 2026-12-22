import Mathlib

namespace BioProblems.Statements.ImpedanceControl

/- arXiv:1809.05936 · Problem J, V_R, weak formulation and Theorems on existence and differentiability · https://arxiv.org/src/1809.05936 -/
def form (x y u v : ℝ) := (x+y)*u + y*v

theorem nonvacuous : form 1 0 0 1 = 0 ∧ form 0 1 1 0 = 1 := by norm_num [form]

end BioProblems.Statements.ImpedanceControl
