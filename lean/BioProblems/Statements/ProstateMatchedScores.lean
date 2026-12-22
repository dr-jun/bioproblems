import Mathlib

/-! PMC3103066 · §§2–4, Eqs. 2.2–2.4, 4.1–4.2
범주별 기울기 분해와 제약, 무효과 경계의 식별성, 병기에 따른 표집과 짝지은 조건부 우도, 베이지안 추론의 전제와 검정 타당성을 대조한다. -/
noncomputable section
namespace BioProblems.Statements.ProstateMatchedScores

def score (a b : ℝ) := a*b
def paired (x y : ℝ) := x/(x+y)
def totalTwo (x y w : ℝ) := x/(x+y+w)
theorem nonvacuous : paired 1 1 = 1/2 := by norm_num [paired]

end BioProblems.Statements.ProstateMatchedScores
