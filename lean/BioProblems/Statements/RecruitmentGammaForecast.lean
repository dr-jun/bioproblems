import Mathlib

namespace BioProblems.Statements.RecruitmentGammaForecast

/- 2411.17393 · §§2–4, Lemmas 1–2, E,S²,A,B and Poisson test · https://arxiv.org/abs/2411.17393 -/
noncomputable def gap (u v x y : ℝ) := (u*x+v*y)*(u*x^3+v*y^3)-(u*x^2+v*y^2)^2
def upper (p α : ℝ) := p ≤ α
theorem nonvacuous : gap 1 1 1 2=2 ∧ ¬ upper (3/4) (1/10) := by
  norm_num [gap,upper]

end BioProblems.Statements.RecruitmentGammaForecast
