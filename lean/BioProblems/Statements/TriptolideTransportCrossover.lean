import Mathlib

/-! PMC6138933 · Table 1, Fig. 1e and drug loading equations
두 회귀직선과 12시간 관측값을 대조하고 봉입률·적재율과 피부 통과 속도에서 제형과 수송 경로를 얼마나 구분하는지 검토한다. -/
noncomputable section
namespace BioProblems.Statements.TriptolideTransportCrossover

def nlc (t : ℝ) := 6.66*t+2.40
def sln (t : ℝ) := 4.232*t+6.54
theorem nonvacuous : nlc 12=82.32 ∧ sln 12=57.324 := by norm_num [nlc,sln]

end BioProblems.Statements.TriptolideTransportCrossover
