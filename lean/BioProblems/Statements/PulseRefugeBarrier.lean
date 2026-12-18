import Mathlib

/- Model (1), threshold conditions λ₁ and λ₂, stroboscopic map (2), Figs. 2–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10605942.1/PMC10605942.1.xml -/
namespace BioProblems.Statements.PulseRefugeBarrier
noncomputable section

def perTumour (t e : ℝ) := 1-t/10-e/(1/100+t)
theorem nonvacuous : (0:ℝ)<1/10 ∧ (1:ℝ)/10 < 1 ∧ 0 < perTumour 2 (3/10) := by
 norm_num [perTumour]

end
end BioProblems.Statements.PulseRefugeBarrier
