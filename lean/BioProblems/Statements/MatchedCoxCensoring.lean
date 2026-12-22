import Mathlib

namespace BioProblems.Statements.MatchedCoxCensoring

/- arXiv:1911.12430 · Causal PH model, Assumptions 1–3, partial score, Theorems 1–2 and Supplement S1 · https://arxiv.org/abs/1911.12430 -/
noncomputable def compensator (p r : ℝ) := (1/4-p*r)/(1-p)
noncomputable def risk (a c b : ℝ) := a*Real.exp b/(c+a*Real.exp b)

theorem nonvacuous : (1/3:ℝ) < 2/5 ∧ compensator (2/5) (1/2) = 1/12 := by
  norm_num [compensator]

end BioProblems.Statements.MatchedCoxCensoring
