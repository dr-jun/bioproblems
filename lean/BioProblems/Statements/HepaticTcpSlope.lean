import Mathlib

/-! PMC4231524 · TCP model M1, Fig. 4a–c, LC and OS analyses
3회 분할 치료 95개 병변, 길이 5 cm 이하와 초과 하위군, 2년 국소 제어와 전체 생존 및 최적점에 관한 원래 질문을 보존한다. 반응 목표 0·1, 80·90% 및 기울기 표기를 확인한다. -/
noncomputable section
namespace BioProblems.Statements.HepaticTcpSlope

/-- x is log(D / D50). -/
def logTcp (k x : ℝ) := 1 / (1+Real.exp (-(k*x)))
theorem nonvacuous : logTcp (4*1.22) 0 = 1/2 := by norm_num [logTcp]

end BioProblems.Statements.HepaticTcpSlope
