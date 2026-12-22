import Mathlib

/-! 1303.6374 · Eqs. (1)–(4), aneuploidy error threshold and A Diversification Factor
염색체 조각 수 c가 양의 정수일 때 복제 정확도와 상대 적합도의 엄격한 조건, 근사와 경계, 종양에서 다양화 인자가 재활성화된다는 저자 추측을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.ChromosomeFidelity

def survives (s a : ℝ) (c : ℕ) := 1 < s*a^c
theorem nonvacuous : survives 2 (9/10) 2 := by norm_num [survives]

end BioProblems.Statements.ChromosomeFidelity
