import Mathlib

/-! 2510.18589 · Inheritance entropy, SKH model, GW extinction, mutation lag and RR null ensemble
동일한 조건에서도 집락별 증식과 비활동의 공간적 계보 구조가 달라질 수 있는 이유를 밝힌다. 유한 세대 계보, 유전 지연, 비유전 대조, 멸종과 퇴화 경계를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.MarrowInheritanceEntropy

def grouped (w a b : ℝ) := w*a^2+(1-w)*b^2
def splitPair (w a b : ℝ) := w*a*(1-a)+(1-w)*b*(1-b)
theorem nonvacuous : grouped (2/3) (1/4) (1/2) = 1/8 := by norm_num [grouped]

end BioProblems.Statements.MarrowInheritanceEntropy
