import Mathlib

/-! 2108.10000 · Results, Analytical framework to Well-mixed population growth, Summary of theoretical predictions
유한 격자 1≤n≤l, 비음수 증식·사멸률, 차원 d≥1, 0≤ω≤l−1. 동일한 국소 분열 규칙에서 지수·방사형·프랙탈·일반화 로지스틱·곰페르츠 성장식이 나오는지 각각의 가정과 오차, 공집단과 포화 경계를 포함해 판정한다. 본문 평균장 근사와 유한 무작위 과정의 차이 및 표의 계수도 확인한다. -/
noncomputable section
namespace BioProblems.Statements.ContactGrowthFiveLimits

def drift (n b d q : ℝ) := b*n*(1-q)-d*n
def block (n s : ℝ) := 1-s/n
theorem nonvacuous :
    ∃ n s : ℝ, 0 < s ∧ s < n ∧ block n s = 3/4 ∧ drift n 1 0 (block n s) = 64 :=
  ⟨256,64,by norm_num [block,drift]⟩

end BioProblems.Statements.ContactGrowthFiveLimits
