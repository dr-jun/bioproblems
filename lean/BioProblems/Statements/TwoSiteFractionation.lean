import Mathlib

/- Eqs. (1)–(10), Table 1, §2.3 and Fig. 4A–D
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6275030.1/PMC6275030.1.xml -/
namespace BioProblems.Statements.TwoSiteFractionation
noncomputable section

def bed (n x : ℝ) := n*x*(1+x/20)
def jump (c d i s p : ℝ) := c*s+(d+c*(1-s)*(1-p))+(i+c*(1-s)*p)

theorem nonvacuous : bed 4 10 = 60 ∧ (5:ℝ)*12 = 60 := by norm_num [bed]

end
end BioProblems.Statements.TwoSiteFractionation
