import Mathlib

/- Equations 1–6, Table 2, Figs. 2–5 and sensitivity analysis
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11176455.1/PMC11176455.1.xml -/
namespace BioProblems.Statements.PsoriasisCommonFeedback
noncomputable section

def cellFlux (α c γ z x : ℝ) := α+c*z-γ*x
def drive (β e p : ℝ) := β*e*p

theorem nonvacuous : cellFlux 1 1 0.2 0 5=0 ∧ drive 4 2 (1/2)=4 := by
  norm_num [cellFlux,drive]

end
end BioProblems.Statements.PsoriasisCommonFeedback
