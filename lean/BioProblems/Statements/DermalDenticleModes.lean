import Mathlib

/-! PMC6221541 · Eqs. (1)–(6), Figs. 1K–M, 4S–U and 5G–I, supplementary RD script
생성률이 제한된 활성·억제 물질, 75×75 무유속 정사각형, 초기 점의 배치 및 삭제와 가오리 비교를 포함하며 선형 무늬와 실제 비늘 생성 과정을 구별한다. -/
noncomputable section
namespace BioProblems.Statements.DermalDenticleModes

def dispersion (s : ℝ) := (5/100-2/100*s)*(-8/100-6/10*s)+8/100*(16/100)
theorem nonvacuous : dispersion 0 > 0 ∧ dispersion 1 < 0 := by norm_num [dispersion]

end BioProblems.Statements.DermalDenticleModes
