import Mathlib

/-! PMC6868165 · Eqs. (1)–(6), relaxation spectrum, Yeoh model and fluid transport
양의 완화시간과 비음수 스펙트럼에서 계단 압축 뒤의 응력 감소, 관측 시점과 계수 식별, 초기 종양의 조직 변형 해석을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.CollagenRelaxationSpectrum

def sample (w a b : ℝ) (i : ℕ) := w*a^i+(1-w)*b^i
theorem nonvacuous : sample (1/2) (1/4) (3/4) 1=1/2 := by norm_num [sample]

end BioProblems.Statements.CollagenRelaxationSpectrum
