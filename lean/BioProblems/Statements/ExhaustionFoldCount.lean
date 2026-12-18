import Mathlib

/- Eqs. (11)–(23), §§3.4–3.5 and Fig. 3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11965189.1/PMC11965189.1.xml -/
namespace BioProblems.Statements.ExhaustionFoldCount
noncomputable section

def balance (x : ℝ) : ℝ :=
 ((1-x)*(1+2*x)-18/17)*(1+16*x^2)-9*x/17

theorem nonvacuous : (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < 1 ∧ balance (1/4) = 0 := by
 norm_num [balance]

end
end BioProblems.Statements.ExhaustionFoldCount
