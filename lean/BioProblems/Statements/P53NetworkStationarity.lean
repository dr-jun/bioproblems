import Mathlib

/- Figures 1–2 and equations 1–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3888710.1/PMC3888710.1.xml -/
namespace BioProblems.Statements.P53NetworkStationarity
noncomputable section

def hdacShare : ℝ := 2315178/15181436

theorem nonvacuous : 0 < hdacShare ∧ hdacShare < 1 ∧
    (1:ℝ)/3 + 1/3 + 4/9 = 10/9 := by norm_num [hdacShare]

end
end BioProblems.Statements.P53NetworkStationarity
