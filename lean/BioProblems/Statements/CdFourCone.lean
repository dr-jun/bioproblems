import Mathlib

/- Eqs. (1)–(7), (20)–(30), Tables 1–2, §3.4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7049850.1/PMC7049850.1.xml -/
namespace BioProblems.Statements.CdFourCone
noncomputable section

def lysis (d s z : ℝ) := d*z/(s+z)
def margin (source loss ratio : ℝ) := source-loss*ratio

theorem nonvacuous : (0:ℝ) < 431/1000 - (641/10^13)*(208/10^9)*(625*10^8)/(412/10000) ∧
    (4:ℝ) < (65/10^12)*(62*10^9) := by norm_num

end
end BioProblems.Statements.CdFourCone
