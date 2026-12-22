import Mathlib

/-! PMC4238020 · Figs. 2c, 3e–g, 5b, Results on telegraph switching and intrinsic noise
생쥐 배아 줄기세포에서 혈청 및 2i 조건별 전사 펄스와 두 대립유전자 변동을 설명한다. 양의 전환·분해율과 독립 복사본, 관측 간격 및 세포 외부 요인의 영향을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.NanogTelegraphMoments

def duty (a b : ℝ) := a/(a+b)
def excess (a b d e : ℝ) := e*b/((a+b)*(a+b+d))
theorem nonvacuous : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 0 < duty a b ∧ duty a b < 1 ∧
    0 < excess a b 1 1 := ⟨1,1,by norm_num [duty,excess]⟩

end BioProblems.Statements.NanogTelegraphMoments
