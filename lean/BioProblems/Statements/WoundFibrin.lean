import Mathlib

namespace BioProblems.Statements.WoundFibrin

/- PMC13730640 · Equations 2.1–2.14, kinetic system, randomized sensitivity analysis and reduced model · https://pmc-oa-opendata.s3.amazonaws.com/PMC13730640.1/PMC13730640.1.xml -/
def conserved (i a t o c d f i₀ t₀ f₀ : ℝ) :=
  i+a+o+c+2*d+f=i₀+f₀ ∧ t+o+c+d=t₀

theorem nonvacuous : conserved 3 0 2 0 0 0 1 3 2 1 := by norm_num [conserved]

end BioProblems.Statements.WoundFibrin
