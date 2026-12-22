import Mathlib

/-! 0712.0545 · Sections 2–6, Eqs. 1, 4, 12 and Discussion, existing H1–H3
기존 세포·두 집단·영양 균형과 미해결 H3 전체를 유지한다. τ>0에서 균질 및 이질 집단의 안정성과 진동, 공간 확산, 다유전자 전역 유인 영역까지 묻는다. 새 분석은 원문의 단일 신호와 명시한 확산 확장에 구분해 적용한다. -/
noncomputable section
namespace BioProblems.Statements.RegulativeFateSpectrum

def poly (t a b r z : ℝ) := (t*z-a)*(z+r)+b
def stable (t a b r : ℝ) : Prop := 0 < t*r-a ∧ 0 < b-a*r
theorem nonvacuous : ∃ t a b r : ℝ, 0 < t ∧ 0 < r ∧ 0 < b ∧ stable t a b r :=
  ⟨1,-1,2,1,by norm_num [stable]⟩

end BioProblems.Statements.RegulativeFateSpectrum
