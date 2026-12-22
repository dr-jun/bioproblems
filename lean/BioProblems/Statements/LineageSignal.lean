import Mathlib

namespace BioProblems.Statements.LineageSignal

/- PMC5653659 · Methods, Eq 1–3, stochastic differentiation model and perturbations · https://pmc-oa-opendata.s3.amazonaws.com/PMC5653659.1/PMC5653659.1.xml -/
def quartic (w : ℝ) := w^4 - 4*w^3+8*w^2-4

theorem nonvacuous : quartic 0 < 0 ∧ 0 < quartic 1 := by norm_num [quartic]

end BioProblems.Statements.LineageSignal
